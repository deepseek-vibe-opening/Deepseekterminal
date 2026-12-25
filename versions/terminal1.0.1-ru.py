# linux_cmd.py
import base64
import codecs
import ctypes
import difflib
import glob as globmod
import io
import json
import os
import re
import shutil
import subprocess
import sys
import time
import uuid
from contextlib import redirect_stdout


class C:
    RESET  = "\033[0m"
    BOLD   = "\033[1m"
    GREEN  = "\033[92m"
    BLUE   = "\033[94m"
    CYAN   = "\033[96m"
    YELLOW = "\033[93m"
    RED    = "\033[91m"
    GRAY   = "\033[90m"


HISTORY = []
OLD_CWD = None
OUTPUT_COLOR = None  # цвет вывода команд (не промпта)
SCRIPT_PATH = os.path.abspath(__file__)  # запоминаем до любых cd

COLOR_WORDS = {
    "black":   30, "red":     31, "green":  32, "yellow": 33,
    "blue":    34, "magenta": 35, "cyan":   36, "white":  37,
    "gray":    90, "grey":    90,
    "bright_red":     91, "bright_green":  92, "bright_yellow": 93,
    "bright_blue":    94, "bright_magenta": 95, "bright_cyan": 96,
    "bright_white":   97,
}

# команды cmd.exe, которые задают вопросы (Y/N) — их перехватывать нельзя
NO_CAPTURE_NATIVE = {
    "del", "erase", "copy", "move", "xcopy", "rd", "rmdir",
    "set", "more", "choice", "timeout", "pause",
}

# максимальный размер файла для бэкапа в undo (5 ГБ)
UNDO_MAX_BACKUP_SIZE = 5 * 1024 ** 3

# ───────────────────────── undo ─────────────────────────
UNDO_STACK = []  # список (описание, функция_отката)
UNDO_BACKUP_DIR = os.path.join(os.environ.get("TEMP", os.getcwd()), "linux_cmd_undo")
UNDO_SESSION = uuid.uuid4().hex[:8]  # чтобы сессии не пересекались


def undo_push(description: str, action):
    UNDO_STACK.append((description, action))


def undo_backup_file(path: str):
    """Копирует файл в бэкап, если он меньше UNDO_MAX_BACKUP_SIZE.
    Возвращает путь бэкапа или None."""
    try:
        size = os.path.getsize(path)
        if size > UNDO_MAX_BACKUP_SIZE:
            return None
        os.makedirs(UNDO_BACKUP_DIR, exist_ok=True)
        name = f"{UNDO_SESSION}_{len(UNDO_STACK)}_{os.path.basename(path)}"
        backup = os.path.join(UNDO_BACKUP_DIR, name)
        shutil.copy2(path, backup)
        return backup
    except OSError:
        return None


def undo_backup_tree(path: str):
    """Копирует папку в бэкап. Возвращает путь бэкапа или None."""
    try:
        os.makedirs(UNDO_BACKUP_DIR, exist_ok=True)
        name = f"{UNDO_SESSION}_{len(UNDO_STACK)}_{os.path.basename(os.path.normpath(path))}"
        backup = os.path.join(UNDO_BACKUP_DIR, name)
        if os.path.exists(backup):
            shutil.rmtree(backup, ignore_errors=True)
        shutil.copytree(path, backup)
        return backup
    except (OSError, shutil.Error):
        return None


def undo_cleanup():
    """Удаляет бэкапы этой сессии из %TEMP%."""
    try:
        if not os.path.isdir(UNDO_BACKUP_DIR):
            return
        prefix = f"{UNDO_SESSION}_"
        for entry in os.listdir(UNDO_BACKUP_DIR):
            if entry.startswith(prefix):
                full = os.path.join(UNDO_BACKUP_DIR, entry)
                if os.path.isdir(full):
                    shutil.rmtree(full, ignore_errors=True)
                else:
                    try:
                        os.remove(full)
                    except OSError:
                        pass
        try:
            if not os.listdir(UNDO_BACKUP_DIR):
                os.rmdir(UNDO_BACKUP_DIR)
        except OSError:
            pass
    except OSError:
        pass


def cmd_undo(args, stdin=None):
    """undo — откатить последнее файловое действие (cd/sudo/color не в счёт)."""
    if not UNDO_STACK:
        err("undo: откатывать нечего")
        return
    description, action = UNDO_STACK[-1]
    try:
        action()
        UNDO_STACK.pop()
        emit_line(f"{C.GRAY}откачено: {description}{C.RESET}")
    except Exception as e:
        UNDO_STACK.pop()
        err(f"undo: не удалось откатить '{description}': {e}")


def err(msg, color=C.RED):
    sys.stdout.flush()
    print(f"{color}{msg}{C.RESET}", file=sys.stderr, flush=True)


# ───────────────────────── иконка окна ─────────────────────────
def set_window_icon(ico_path: str):
    if not os.path.isfile(ico_path):
        return
    try:
        load = ctypes.windll.user32.LoadImageW
        load.restype = ctypes.c_void_p
        hicon = load(None, ico_path, 1, 0, 0, 0x00000010)
        if not hicon:
            return
        get_window = ctypes.windll.kernel32.GetConsoleWindow
        get_window.restype = ctypes.c_void_p
        hwnd = get_window()
        if hwnd:
            send = ctypes.windll.user32.SendMessageW
            send.argtypes = [ctypes.c_void_p, ctypes.c_uint, ctypes.c_void_p, ctypes.c_void_p]
            send(hwnd, 0x0080, 0, hicon)
            send(hwnd, 0x0080, 1, hicon)
    except Exception:
        pass


def set_window_title(title: str):
    """Меняет заголовок окна консоли."""
    try:
        get_window = ctypes.windll.kernel32.GetConsoleWindow
        get_window.restype = ctypes.c_void_p
        hwnd = get_window()
        if hwnd:
            set_title = ctypes.windll.user32.SetWindowTextW
            set_title.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p]
            set_title(hwnd, title)
    except Exception:
        pass


# ───────────────────────── разбор строки ─────────────────────────
class Word(str):
    quoted = False


def parse(line: str):
    segments, words, buf = [], [], []
    quote, quoted, has_word = None, False, False
    start, i = 0, 0
    redirect, redirect_mode, complex_ops = None, None, False

    def flush():
        nonlocal buf, quoted, has_word, redirect
        if has_word:
            w = Word("".join(buf))
            w.quoted = quoted
            if redirect_mode and redirect is None:
                redirect = w
            else:
                words.append(w)
        buf, quoted, has_word = [], False, False

    def end_segment(pos):
        nonlocal words
        flush()
        if not redirect_mode:
            segments.append((line[start:pos].strip(), words))
            words = []

    while i < len(line):
        ch = line[i]
        if quote:
            if ch == quote:
                quote = None
            else:
                buf.append(ch)
        elif ch == '"' or (ch == "'" and (not buf or buf[-1] == "=")):
            quote, quoted, has_word = ch, True, True
        elif ch.isspace():
            flush()
        elif ch == "|" and line[i + 1:i + 2] != "|" and line[i - 1:i] != "|":
            if redirect_mode:
                raise ValueError("| после перенаправления в файл не поддерживается")
            end_segment(i)
            start = i + 1
        elif ch == ">" and not (not quoted and "".join(buf) in ("1", "2")):
            end_segment(i)
            redirect_mode = "a" if line[i + 1:i + 2] == ">" else "w"
            if redirect_mode == "a":
                i += 1
        else:
            if ch in "&<|>":
                complex_ops = True
            buf.append(ch)
            has_word = True
        i += 1

    if redirect_mode:
        flush()
        if segments:
            segments[-1][1].extend(words)
        if redirect is None:
            raise ValueError("не указан файл после >")
    else:
        end_segment(len(line))

    if quote:
        raise ValueError("не закрыта кавычка")
    return segments, (redirect, redirect_mode), complex_ops


def expand_path(word: str) -> str:
    if getattr(word, "quoted", False):
        return os.path.expandvars(word)
    return os.path.expanduser(os.path.expandvars(word))


def expand_paths(args):
    out = []
    for a in args:
        path = expand_path(a)
        if not getattr(a, "quoted", False) and any(ch in path for ch in "*?"):
            matches = sorted(globmod.glob(path))
            out.extend(matches or [path])
        else:
            out.append(path)
    return out


def split_flags(args, allowed, name):
    flags, rest, only_paths = set(), [], False
    for a in args:
        if not only_paths and a == "--":
            only_paths = True
        elif not only_paths and a.startswith("-") and len(a) > 1:
            unknown = set(a[1:]) - set(allowed)
            if unknown:
                err(f"{name}: неизвестный флаг -{''.join(sorted(unknown))}")
                return None, None
            flags.update(a[1:])
        else:
            rest.append(a)
    return flags, rest


# ───────────────────────── чтение файлов ─────────────────────────
def read_text(path: str):
    with open(path, "rb") as f:
        data = f.read()
    if data.startswith((codecs.BOM_UTF16_LE, codecs.BOM_UTF16_BE)):
        text = data.decode("utf-16", errors="replace")
    elif b"\x00" in data:
        return None
    else:
        try:
            text = data.decode("utf-8-sig")
        except UnicodeDecodeError:
            text = data.decode("cp1251", errors="replace")
    return text.replace("\r\n", "\n")


def inputs(name, files, stdin):
    if not files:
        if stdin is None:
            err(f"({name}: читаю ввод, Ctrl+Z + Enter для конца)", C.GRAY)
            stdin = sys.stdin.read()
        yield "-", stdin
        return
    for path in expand_paths(files):
        if path == "-":
            yield "-", stdin if stdin is not None else sys.stdin.read()
            continue
        if os.path.isdir(path):
            err(f"{name}: {path}: Is a directory")
            continue
        try:
            text = read_text(path)
        except OSError as e:
            err(f"{name}: {path}: {e.strerror or e}")
            continue
        if text is None:
            err(f"{name}: {path}: binary file (skipped)", C.YELLOW)
            continue
        yield path, text


def colorize(text: str) -> str:
    if OUTPUT_COLOR and text and sys.stdout.isatty():
        return f"\033[{OUTPUT_COLOR}m{text}{C.RESET}"
    return text


def emit(text: str):
    sys.stdout.write(colorize(text))
    if text and not text.endswith("\n") and sys.stdout.isatty():
        sys.stdout.write("\n")


def emit_line(text: str):
    sys.stdout.write(colorize(text + "\n"))


# ───────────────────────── встроенные команды ─────────────────────────
def cmd_help(args, stdin=None):
    builtin_help = [
        ("cd [путь]",        "сменить папку (cd - вернуться назад, cd ~ домой)"),
        ("pwd",              "показать текущую папку"),
        ("ls / ll / la",     "список файлов (ll = ls -la, la = ls -a)"),
        ("mkdir путь",       "создать папку (все недостающие по пути)"),
        ("rmdir путь",       "удалить пустую папку"),
        ("mkfile файл",      "создать пустой файл (не перезаписывает)"),
        ("rmfile файл...",   "удалить файл(ы) (можно маски: *.txt)"),
        ("cp [-r] src dst",  "копировать файл/папку (-r для папок)"),
        ("mv src dst",       "переместить/переименовать"),
        ("cat файл...",      "показать содержимое файлов"),
        ("grep [-inv] шаблон файл...", "поиск по строкам (i — без регистра, n — номера, v — инверсия)"),
        ("run файл [-wia прог]", "открыть файл через ассоциацию или указанной программой"),
        ("which команда...", "показать, откуда команда"),
        ("df",               "свободное место на дисках"),
        ("kill [-f] [-prc имя] ...", "завершить процесс: PID или -prc <имя>, -f — принудительно"),
        ("history",          "история команд"),
        ("color [цвет|reset]", "цвет вывода команд (red, green, cyan, ...)"),
        ("undo",             "откатить последнее файловое действие (cd/sudo/color не в счёт)"),
        ("sudo [команда]",   "запустить от администратора (UAC)"),
        ("help",             "эта справка"),
        ("exit / quit",      "выход (чистит временные бэкапы undo)"),
    ]

    print(f"{C.BOLD}{C.CYAN}═══ Встроенные команды терминала ═══{C.RESET}")
    for name, desc in builtin_help:
        print(f"  {C.BOLD}{C.GREEN}{name:<32}{C.RESET} {desc}")

    print()
    print(f"{C.BOLD}{C.CYAN}═══ Команды Windows (cmd.exe) ═══{C.RESET}")
    try:
        sys.stdout.flush()
        if sys.stdout.isatty():
            subprocess.run("help", shell=True)
        else:  # help | grep, help > файл
            proc = subprocess.run("help", shell=True, stdout=subprocess.PIPE)
            sys.stdout.write(proc.stdout.decode(pipe_encoding(), errors="replace")
                             .replace("\r\n", "\n"))
    except OSError as e:
        err(f"help: не удалось вызвать cmd.exe help: {e}")


def cmd_color(args, stdin=None):
    global OUTPUT_COLOR
    if not args:
        if OUTPUT_COLOR:
            print(f"текущий цвет вывода: {OUTPUT_COLOR}")
        else:
            print("цвет вывода: по умолчанию")
        return
    name = args[0].lower()
    if name in ("reset", "default", "off", "none"):
        OUTPUT_COLOR = None
        return
    if name not in COLOR_WORDS:
        err(f"color: неизвестный цвет '{args[0]}'. "
            f"Доступно: {', '.join(sorted(COLOR_WORDS))}, reset")
        return
    OUTPUT_COLOR = COLOR_WORDS[name]


def cmd_cd(args, stdin=None):
    global OLD_CWD
    if not args:
        print(os.getcwd())
        return
    if args[0] == "-":
        if OLD_CWD is None:
            err("cd: предыдущей папки ещё нет")
            return
        path = OLD_CWD
    else:
        path = expand_path(args[0]) if len(args) == 1 else expand_path(" ".join(args))
    try:
        current = os.getcwd()
        os.chdir(path)
        OLD_CWD = current
        # cd — состояние терминала, в undo не попадает
    except OSError as e:
        err(f"cd: {path}: {e.strerror or e}")


def cmd_pwd(args, stdin=None):
    emit_line(os.getcwd())


def is_hidden(entry):
    if entry.name.startswith("."):
        return True
    try:
        attrs = getattr(entry.stat(follow_symlinks=False), "st_file_attributes", 0)
    except OSError:
        return False
    return bool(attrs & 2)


def cmd_ls(args, stdin=None, show_all=False, long=False):
    flags, paths = split_flags(args, "alh1", "ls")
    if flags is None:
        return
    show_all = show_all or "a" in flags
    long = long or "l" in flags
    paths = expand_paths(paths) or ["."]

    def show(name, full, is_dir):
        label = name + ("/" if is_dir else "")
        if is_dir and sys.stdout.isatty() and not OUTPUT_COLOR:
            label = f"{C.BLUE}{label}{C.RESET}"
        if long:
            try:
                st = os.stat(full)
                when = time.strftime("%Y-%m-%d %H:%M", time.localtime(st.st_mtime))
                size = st.st_size
                if "h" in flags:
                    for unit in ("B", "K", "M", "G", "T"):
                        if size < 1024 or unit == "T":
                            break
                        size /= 1024
                    size = f"{size:.1f}{unit}" if unit != "B" else f"{size}B"
                label = f"{size:>12}  {when}  {label}"
            except OSError:
                pass
        emit_line(label)

    for path in paths:
        if os.path.isdir(path):
            if len(paths) > 1:
                emit_line(f"{path}:")
            try:
                with os.scandir(path) as it:
                    entries = sorted(it, key=lambda e: e.name.lower())
            except OSError as e:
                err(f"ls: {path}: {e.strerror or e}")
                continue
            for e in entries:
                if show_all or not is_hidden(e):
                    show(e.name, e.path, e.is_dir())
        elif os.path.exists(path):
            show(path, path, False)
        else:
            err(f"ls: {path}: No such file or directory")


def cmd_ll(args, stdin=None):
    cmd_ls(args, show_all=True, long=True)


def cmd_la(args, stdin=None):
    cmd_ls(args, show_all=True)


def cmd_rmdir(args, stdin=None):
    for path in expand_paths(args):
        path = os.path.abspath(path)
        if not os.path.isdir(path):
            err(f"rmdir: {path}: No such directory")
            continue
        try:
            os.rmdir(path)
            undo_push(f"восстановить папку {path}",
                      lambda p=path: os.makedirs(p, exist_ok=True))
        except OSError as e:
            err(f"rmdir: {path}: {e.strerror or e}")


def cmd_mkdir(args, stdin=None):
    flags, paths = split_flags(args, "p", "mkdir")
    if flags is None:
        return
    if not paths:
        err("mkdir: не указан путь")
        return
    for path in map(expand_path, paths):
        try:
            missing = []
            probe = os.path.abspath(path)
            while not os.path.exists(probe):
                missing.append(probe)
                parent = os.path.dirname(probe)
                if parent == probe:
                    break
                probe = parent
            os.makedirs(path, exist_ok=True)
            if missing:
                top = missing[-1]
                def rollback(created=tuple(missing)):
                    for p in created:  # от самой вложенной к верхней
                        if os.path.isdir(p):
                            os.rmdir(p)
                undo_push(f"удалить созданную папку {top}", rollback)
        except OSError as e:
            err(f"mkdir: {path}: {e.strerror or e}")


def cmd_rmfile(args, stdin=None):
    """rmfile файл... — удалить файлы (можно маски: *.txt).
    Бэкап для undo делается только для файлов меньше 5 ГБ."""
    if not args:
        err("rmfile: не указан файл")
        return
    for raw in args:
        for path in expand_paths([raw]):
            path = os.path.abspath(path)
            if os.path.isdir(path):
                err(f"rmfile: {path}: это папка, используй rmdir")
                continue
            if not os.path.exists(path):
                err(f"rmfile: {raw}: No such file or directory")
                continue
            try:
                size = os.path.getsize(path)
            except OSError as e:
                err(f"rmfile: {path}: {e.strerror or e}")
                continue
            backup = undo_backup_file(path)
            try:
                os.remove(path)
                emit_line(f"{C.GRAY}удалён: {path}{C.RESET}")
                if backup:
                    def rollback(t=path, b=backup):
                        shutil.copy2(b, t)
                    undo_push(f"восстановить {path}", rollback)
                elif size > UNDO_MAX_BACKUP_SIZE:
                    err(f"rmfile: {path}: файл больше 5 ГБ — удалён без бэкапа, undo его не вернёт", C.YELLOW)
                else:
                    err(f"rmfile: {path}: удалён, но бэкап не удался — undo недоступен", C.YELLOW)
            except PermissionError:
                err(f"rmfile: {path}: Permission denied")
            except OSError as e:
                err(f"rmfile: {path}: {e.strerror or e}")


def copy_or_move(name, args, move):
    flags, paths = split_flags(args, "f" if move else "rRf", name)
    if flags is None:
        return
    if len(paths) < 2:
        err(f"{name}: нужны источник и назначение")
        return
    # всегда абсолютные пути: иначе undo зависит от текущей папки
    dest = os.path.abspath(expand_path(paths[-1]))
    sources = [os.path.abspath(p) for p in expand_paths(paths[:-1])]
    if len(sources) > 1 and not os.path.isdir(dest):
        err(f"{name}: {dest}: не папка")
        return
    for src in sources:
        try:
            if not os.path.exists(src):
                err(f"{name}: {src}: No such file or directory")
                continue
            target = dest
            if os.path.isdir(dest):
                target = os.path.join(dest, os.path.basename(os.path.normpath(src)))
            if os.path.exists(target) and os.path.samefile(src, target):
                err(f"{name}: {src}: источник и назначение совпадают")
                continue
            if os.path.isdir(src):
                real_src = os.path.normcase(os.path.realpath(src))
                real_dst = os.path.normcase(os.path.realpath(target))
                if real_dst.startswith(real_src + os.sep):
                    err(f"{name}: {src}: нельзя переместить или скопировать папку в саму себя")
                    continue
                if not move and not flags & {"r", "R"}:
                    err(f"{name}: {src}: это папка, нужен флаг -r")
                    continue

            backup = None
            existed = os.path.exists(target)
            if existed:
                if os.path.isdir(target):
                    backup = undo_backup_tree(target)
                else:
                    backup = undo_backup_file(target)

            if move:
                # если target оказался папкой, shutil.move кладёт src внутрь неё
                target = shutil.move(src, target)
            elif os.path.isdir(src):
                shutil.copytree(src, target, dirs_exist_ok=True)
            else:
                shutil.copy2(src, target)

            if move:
                replaced = backup  # файл или папка, либо None
                def rollback(s=src, t=target, b=replaced):
                    if not os.path.exists(t):
                        raise FileNotFoundError(f"{t} уже нет")
                    shutil.move(t, s)
                    if b:
                        if os.path.isdir(b):
                            shutil.copytree(b, t)
                        else:
                            shutil.copy2(b, t)
                undo_push(f"вернуть {target} → {src}", rollback)
                if existed and not backup:
                    err(f"{name}: {target}: перезаписан без бэкапа, undo его не вернёт", C.YELLOW)
            else:
                if existed and backup:
                    def rollback(t=target, b=backup):
                        if os.path.isdir(t):
                            shutil.rmtree(t, ignore_errors=True)
                        if os.path.isdir(b):
                            shutil.copytree(b, t)
                        else:
                            shutil.copy2(b, t)
                    undo_push(f"восстановить {target} из бэкапа", rollback)
                elif not existed:
                    def rollback(t=target):
                        if os.path.isfile(t):
                            os.remove(t)
                        elif os.path.isdir(t):
                            shutil.rmtree(t, ignore_errors=True)
                    undo_push(f"удалить копию {target}", rollback)
                else:
                    err(f"{name}: {target}: перезаписан, но бэкап не удался — undo недоступен", C.YELLOW)
        except (OSError, shutil.Error) as e:
            err(f"{name}: {src}: {e}")


def cmd_cp(args, stdin=None):
    copy_or_move("cp", args, move=False)


def cmd_mv(args, stdin=None):
    copy_or_move("mv", args, move=True)


def cmd_run(args, stdin=None):
    """run <файл> [-wia <программа>] — открыть через ассоциацию или указанной программой."""
    if not args:
        err("run: не указан файл")
        return

    # если -wia встретился раньше файла — ошибка
    if args[0].lower() == "-wia":
        err("run: сначала укажи файл, потом -wia <программа>")
        return

    path = os.path.abspath(expand_path(args[0]))
    if not os.path.exists(path):
        err(f"run: {args[0]}: No such file or directory")
        return

    app = None
    rest = args[1:]
    if rest:
        if rest[0].lower() != "-wia":
            err(f"run: неизвестный аргумент '{rest[0]}' (ожидается -wia)")
            return
        if len(rest) < 2:
            err("run: после -wia нужна программа")
            return
        app = rest[1]
        if len(rest) > 2:
            err(f"run: лишние аргументы: {' '.join(rest[2:])}")
            return

    if app:
        app_path = expand_path(app)
        resolved = shutil.which(app_path) or (app_path if os.path.exists(app_path) else None)
        if not resolved:
            err(f"run: программа не найдена: {app}")
            return
        try:
            subprocess.Popen([resolved, path])
            emit_line(f"{C.GRAY}запущено: {path} через {resolved}{C.RESET}")
        except OSError as e:
            err(f"run: {app}: {e}")
    else:
        try:
            os.startfile(path)
            emit_line(f"{C.GRAY}запущено: {path}{C.RESET}")
        except OSError as e:
            err(f"run: {args[0]}: {e}")


def cmd_cat(args, stdin=None):
    for _, text in inputs("cat", args, stdin):
        emit(text)


def cmd_grep(args, stdin=None):
    flags, rest = split_flags(args, "inv", "grep")
    if flags is None:
        return
    if not rest:
        err("grep: не указан паттерн")
        return
    try:
        rx = re.compile(rest[0], re.IGNORECASE if "i" in flags else 0)
    except re.error as e:
        err(f"grep: {e}")
        return
    files = expand_paths(rest[1:])
    for path, text in inputs("grep", rest[1:], stdin):
        for num, line in enumerate(text.splitlines(), 1):
            if bool(rx.search(line)) != ("v" in flags):
                prefix = f"{path}:" if len(files) > 1 else ""
                number = f"{num}:" if "n" in flags else ""
                emit_line(f"{prefix}{number}{line}")


def cmd_mkfile(args, stdin=None):
    if not args:
        err("mkfile: не указано имя файла")
        return
    for raw in args:
        path = expand_path(raw)
        if path.endswith(("/", "\\")):
            err(f"mkfile: {raw}: это директория, а не файл")
            continue
        try:
            with open(path, "x", encoding="utf-8"):
                pass
            abs_path = os.path.abspath(path)
            emit_line(f"{C.GRAY}создан: {abs_path}{C.RESET}")
            undo_push(f"удалить {abs_path}",
                      lambda p=abs_path: os.remove(p) if os.path.exists(p) else None)
        except FileExistsError:
            err(f"mkfile: {raw}: файл уже существует", C.YELLOW)
        except PermissionError:
            err(f"mkfile: {raw}: Permission denied (попробуй через sudo или другую папку)")
        except OSError as e:
            err(f"mkfile: {raw}: {e.strerror or e}")


def cmd_which(args, stdin=None):
    for name in args:
        if name in BUILTIN_FUNCS:
            emit_line(f"{name}: встроенная команда")
        else:
            emit_line(shutil.which(name) or f"{name}: не найдено")


def cmd_df(args, stdin=None):
    gb = 1024 ** 3
    emit_line(f"{'Диск':<6}{'Всего':>10}{'Занято':>10}{'Свободно':>10}")
    for letter in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
        root = f"{letter}:\\"
        if os.path.exists(root):
            try:
                u = shutil.disk_usage(root)
            except OSError:
                continue
            emit_line(f"{letter + ':':<6}{u.total / gb:>9.1f}G{u.used / gb:>9.1f}G{u.free / gb:>9.1f}G")


def cmd_kill(args, stdin=None):
    """kill [-f] [-prc имя] PID... | kill [-f] -prc имя"""
    force, by_name, targets = False, False, []
    i = 0
    while i < len(args):
        a = args[i]
        al = a.lower()
        if al in ("-9", "-f", "-kill"):
            force = True
        elif al in ("-prc", "--prc"):
            if i + 1 >= len(args):
                err("kill: после -prc нужно имя процесса (например python.exe)")
                return
            by_name = True
            targets.append(args[i + 1])
            i += 1
        elif al.startswith("-prc="):
            by_name = True
            targets.append(a.split("=", 1)[1])
        elif a.isdecimal():
            targets.append(a)
        elif by_name:
            targets.append(a)
        else:
            err(f"kill: ожидается PID, -f, -prc <имя>, а не '{a}'")
            return
        i += 1

    if not targets:
        err("kill: не указан PID или имя процесса")
        return

    for t in targets:
        if by_name:
            cmd = ["taskkill", "/IM", t] + (["/F"] if force else [])
        else:
            cmd = ["taskkill", "/PID", t] + (["/F"] if force else [])
        subprocess.run(cmd)


def cmd_history(args, stdin=None):
    for i, line in enumerate(HISTORY, 1):
        emit_line(f"{i:>4}  {line}")


# ───────────────────────── sudo ─────────────────────────
def is_admin():
    try:
        return ctypes.windll.shell32.IsUserAnAdmin() != 0
    except Exception:
        return False


def run_sudo(command: str):
    if is_admin():
        if command:
            handle_command(command)
        else:
            err("уже запущено от администратора", C.YELLOW)
        return

    params = [SCRIPT_PATH]
    if command:
        # sudo <команда> — новое окно только для команды, старое не трогаем
        payload = json.dumps({"cwd": os.getcwd(), "cmd": command})
        params += ["--sudo-run", base64.b64encode(payload.encode("utf-8")).decode("ascii")]
    else:
        # sudo без команды — новое окно с тем же состоянием, старое закрываем
        payload = json.dumps({
            "cwd": os.getcwd(),
            "history": HISTORY,
            "color": OUTPUT_COLOR,
        })
        params += ["--sudo-session", base64.b64encode(payload.encode("utf-8")).decode("ascii")]

    print(f"{C.YELLOW}запрашиваю права администратора...{C.RESET}")
    try:
        execute = ctypes.windll.shell32.ShellExecuteW
        execute.restype = ctypes.c_void_p
        ret = execute(None, "runas", sys.executable,
                      subprocess.list2cmdline(params), os.getcwd(), 1)
    except Exception as e:
        err(f"sudo: {e}")
        return
    if (ret or 0) <= 32:
        err("sudo: не удалось получить права администратора")
    elif not command:
        print(f"{C.GRAY}админский терминал открыт в новом окне, закрываю это...{C.RESET}")
        undo_cleanup()
        sys.exit(0)


def cmd_sudo(args, stdin=None):
    run_sudo(subprocess.list2cmdline(args))


BUILTIN_FUNCS = {
    "cd": cmd_cd, "pwd": cmd_pwd,
    "ls": cmd_ls, "ll": cmd_ll, "la": cmd_la,
    "rmdir": cmd_rmdir, "mkdir": cmd_mkdir,
    "cp": cmd_cp, "mv": cmd_mv,
    "run": cmd_run, "cat": cmd_cat,
    "grep": cmd_grep, "mkfile": cmd_mkfile,
    "rmfile": cmd_rmfile,
    "which": cmd_which, "df": cmd_df, "kill": cmd_kill,
    "history": cmd_history, "sudo": cmd_sudo, "color": cmd_color,
    "help": cmd_help, "undo": cmd_undo,
}

SIMPLE_ALIASES = {"ps": "tasklist", "uname": "ver"}

CMD_INTERNAL = {
    "assoc", "break", "call", "cd", "chdir", "cls", "copy", "date", "del",
    "dir", "echo", "endlocal", "erase", "exit", "for", "ftype", "goto", "if", "md",
    "mkdir", "mklink", "move", "path", "pause", "popd", "prompt", "pushd", "rd",
    "rem", "ren", "rename", "rmdir", "set", "setlocal", "shift", "start", "time",
    "title", "type", "ver", "verify", "vol",
}


# ───────────────────────── промпт ─────────────────────────
def prompt():
    user = os.getenv("USERNAME", "user")
    host = os.getenv("COMPUTERNAME", "win")
    cwd = os.getcwd()
    home = os.path.expanduser("~")
    c, h = os.path.normcase(cwd), os.path.normcase(home)
    if c == h or c.startswith(h.rstrip(os.sep) + os.sep):
        cwd = "~" + cwd[len(home):]
    cwd = cwd.replace("\\", "/")
    return (f"{C.BOLD}{C.GREEN}{user}@{host}{C.RESET}"
            f":{C.BOLD}{C.BLUE}{cwd}{C.RESET}$ ")


# ───────────────────────── выполнение ─────────────────────────
def apply_alias(raw: str, words):
    if words and words[0].lower() in SIMPLE_ALIASES:
        alias = SIMPLE_ALIASES[words[0].lower()]
        return re.sub(r'^"?[^\s|<>&"]+"?', alias, raw, count=1)
    return raw


def run_cmd_native(cmd: str, name: str = ""):
    # красим всё, кроме интерактивных команд (они спрашивают Y/N)
    if OUTPUT_COLOR and name not in NO_CAPTURE_NATIVE:
        try:
            proc = subprocess.run(
                cmd, shell=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            out = proc.stdout.decode(pipe_encoding(), errors="replace")
            if out:
                sys.stdout.write(colorize(out))
                if not out.endswith("\n"):
                    sys.stdout.write("\n")
            code = proc.returncode
        except OSError as e:
            err(f"Ошибка: {e}")
            return
    else:
        try:
            code = subprocess.run(cmd, shell=True).returncode
        except OSError as e:
            err(f"Ошибка: {e}")
            return

    if not code:
        return
    err(f"[код возврата: {code}]")
    if name and name not in CMD_INTERNAL and not shutil.which(name):
        close = difflib.get_close_matches(name, BUILTIN_FUNCS.keys(), n=1, cutoff=0.6)
        if close:
            err(f"Может, ты имел в виду '{close[0]}'?", C.YELLOW)


def pipe_encoding():
    try:
        codecs.lookup("oem")
        return "oem"
    except LookupError:
        return "utf-8"


def run_pipeline(segments, redirect):
    target, mode = redirect
    data = None
    enc = pipe_encoding()
    out_file = None
    try:
        if target is not None:
            out_file = expand_path(target)

        for idx, (raw, words) in enumerate(segments):
            if not words:
                err("синтаксическая ошибка рядом с '|'")
                return
            name = words[0].lower()
            last = idx == len(segments) - 1
            capture = not last or out_file is not None

            if name in BUILTIN_FUNCS:
                if capture:
                    buf = io.StringIO()
                    with redirect_stdout(buf):
                        BUILTIN_FUNCS[name](words[1:], data)
                    data = buf.getvalue()
                else:
                    BUILTIN_FUNCS[name](words[1:], data)
            else:
                proc = subprocess.run(
                    apply_alias(raw, words),
                    shell=True,
                    input=None if data is None else data.encode(enc, errors="replace"),
                    stdout=subprocess.PIPE if capture else None,
                )
                if capture:
                    data = proc.stdout.decode(enc, errors="replace").replace("\r\n", "\n")

        if out_file is not None:
            if out_file.lower() not in ("nul", os.devnull):
                with open(out_file, mode, encoding="utf-8") as f:
                    f.write(data or "")
    except OSError as e:
        err(f"Ошибка: {e}")


def handle_command(cmd: str):
    stripped = cmd.strip()
    head, _, tail = stripped.partition(" ")
    if head.lower() == "sudo":
        run_sudo(tail.strip())
        return

    try:
        segments, redirect, complex_ops = parse(stripped)
    except ValueError as e:
        err(f"синтаксическая ошибка: {e}")
        return

    words = segments[0][1] if segments else []
    if not words:
        return
    name = words[0].lower()
    has_builtin = any(w and w[0].lower() in BUILTIN_FUNCS for _, w in segments)

    if complex_ops:
        if has_builtin:
            err("&&, &, || и < со встроенными командами не поддерживаются, вводи по одной")
        else:
            run_cmd_native(stripped)
    elif has_builtin:
        run_pipeline(segments, redirect)
    elif len(segments) == 1 and redirect[0] is None:
        run_cmd_native(apply_alias(stripped, words), name)
    elif name in SIMPLE_ALIASES:
        run_cmd_native(apply_alias(stripped, words))
    else:
        run_cmd_native(stripped)


def safe_handle(cmd: str):
    try:
        handle_command(cmd)
    except KeyboardInterrupt:
        print("^C")
    except Exception as e:
        err(f"Ошибка: {e}")


def main():
    os.system("")
    ico = os.path.join(os.path.dirname(os.path.abspath(__file__)), "terminal.ico")
    set_window_icon(ico)
    set_window_title("terminal")

    if len(sys.argv) >= 3 and sys.argv[1] == "--sudo-session":
        # новое админское окно с тем же состоянием (sudo без команды)
        try:
            payload = json.loads(base64.b64decode(sys.argv[2]).decode("utf-8"))
            os.chdir(payload.get("cwd") or os.getcwd())
            HISTORY.extend(payload.get("history") or [])
            global OUTPUT_COLOR
            OUTPUT_COLOR = payload.get("color")
        except Exception as e:
            err(f"sudo-session: {e}")
        # дальше — обычный цикл, но уже с правами админа
    elif len(sys.argv) >= 3 and sys.argv[1] == "--sudo-run":
        # окно только для одной команды (sudo <команда>)
        try:
            payload = json.loads(base64.b64decode(sys.argv[2]).decode("utf-8"))
            os.chdir(payload["cwd"])
            safe_handle(payload["cmd"])
        except Exception as e:
            err(f"sudo-run: {e}")
        try:
            input(f"{C.GRAY}Enter, чтобы закрыть окно...{C.RESET}")
        except (KeyboardInterrupt, EOFError):
            pass
        undo_cleanup()
        return

    while True:
        try:
            cmd = input(prompt()).strip()
        except KeyboardInterrupt:
            print("^C")
            continue
        except EOFError:
            try:
                print()
                if sys.stdin.isatty():
                    time.sleep(0.05)
                    continue
            except KeyboardInterrupt:
                continue
            break
        if not cmd:
            continue
        HISTORY.append(cmd)
        if cmd.lower() in ("exit", "quit"):
            print(f"{C.YELLOW}Пока!{C.RESET}")
            break
        if cmd.lower() in ("clear", "cls"):
            os.system("cls")
            continue
        safe_handle(cmd)

    undo_cleanup()


if __name__ == "__main__":
    main()