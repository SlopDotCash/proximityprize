#!/usr/bin/env python3
"""
Lint a file or files from mathlib for style.

Sample usage:

    $ ./scripts/lint-style.py $(find Mathlib -name '*.lean')

which will lint all of the Lean files in the specified directories.

The resulting error output will contain one line for each style error
encountered that isn't in the list of allowed / ignored style exceptions.

Paths with no errors will not appear in the output, and the script will
exit with successful return code if there are no errors encountered in
any provided paths.

Paths emitted in the output will match the paths provided on the
command line for any files containing errors -- in particular, linting
a relative path (like ``Mathlib/Foo/Bar.lean``) will produce errors
that contain the relative path, whilst linting absolute paths (like
``/root/mathlib4/Mathlib/Foo/Bar.lean``) will produce errors with the
absolute path.

This script can also be used to regenerate the list of allowed / ignored style
exceptions by redirecting the output to ``style-exceptions.txt``. Use:

    $ ./scripts/update-style-exceptions.sh

to perform this update.
"""

# TODO: This is copied from mathlib currently. eventually that could be avoided with some better scripting

from pathlib import Path
import sys
import re
import shutil
import traceback

ERR_COP = 0 # copyright header
ERR_MOD = 2 # module docstring
ERR_LIN = 3 # line length
ERR_OPT = 6 # set_option
ERR_AUT = 7 # malformed authors list
ERR_TAC = 9 # imported Mathlib.Tactic
ERR_TAC2 = 10 # imported Lake in Mathlib
ERR_IBY = 11 # isolated by
ERR_DOT = 12 # isolated or low focusing dot
ERR_SEM = 13 # the substring " ;"
ERR_WIN = 14 # Windows line endings "\r\n"
ERR_TWS = 15 # trailing whitespace
ERR_CLN = 16 # line starts with a colon
ERR_IND = 17 # second line not correctly indented
ERR_ARR = 18 # space after "←"
ERR_NUM_LIN = 19 # file is too large
ERR_NSP = 20 # non-terminal simp
ERR_ADN = 25 # the string "Adaptation note"

exceptions = []

ERROR_CODES = {
    "ERR_COP": ERR_COP,
    "ERR_MOD": ERR_MOD,
    "ERR_LIN": ERR_LIN,
    "ERR_OPT": ERR_OPT,
    "ERR_AUT": ERR_AUT,
    "ERR_TAC": ERR_TAC,
    "ERR_TAC2": ERR_TAC2,
    "ERR_IBY": ERR_IBY,
    "ERR_DOT": ERR_DOT,
    "ERR_SEM": ERR_SEM,
    "ERR_WIN": ERR_WIN,
    "ERR_TWS": ERR_TWS,
    "ERR_CLN": ERR_CLN,
    "ERR_IND": ERR_IND,
    "ERR_ARR": ERR_ARR,
    "ERR_NSP": ERR_NSP,
    "ERR_ADN": ERR_ADN,
}

SCRIPTS_DIR = Path(__file__).parent.resolve()
ROOT_DIR = SCRIPTS_DIR.parent

# The shared Lean lexer decides what is comment text, so a `"/-"` string
# cannot open a phantom comment here while the proof gates see code.
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))
import lean_lexer


with SCRIPTS_DIR.joinpath("style-exceptions.txt").open(encoding="utf-8") as f:
    for exline in f:
        match = re.match(
            r"(.+) : line \d+ : ([A-Z0-9_]+)(?: : (.*))?$", exline.rstrip("\n"))
        if match is None:
            print(f"Error: unexpected line in style-exceptions.txt: {exline!r}")
            sys.exit(1)
        filename, errno, extra = match.groups()
        path = ROOT_DIR / filename
        if errno == "ERR_NUM_LIN" and extra and extra.strip() and extra.split()[0].isdecimal():
            exceptions += [(ERR_NUM_LIN, path, extra.split()[0])]
        elif errno in ERROR_CODES:
            exceptions += [(ERROR_CODES[errno], path, None)]
        else:
            print(f"Error: unexpected errno in style-exceptions.txt: {errno}")
            sys.exit(1)

new_exceptions = False

def annotate_comments(enumerate_lines):
    """
    Take a list of tuples of enumerated lines of the form
    (line_number, line, ...)
    and return a list of
    (line_number, line, ..., True/False)
    where lines have True attached when they are in comments.
    """
    rows = list(enumerate_lines)
    # Lex the lines as one text: counting `/-` / `-/` substrings let a
    # `"/-"` string open a phantom block comment (hiding every following
    # line, forbidden `set_option` included) and let `/--/` close a doc
    # comment whose body only starts after `/--`. A line is in a comment
    # when it holds no live code or literal character; blank lines keep
    # the historical True so import scans skip them.
    kind = lean_lexer.lex("".join(line for _, line, *_ in rows)).kind
    offset = 0
    for line_nr, line, *rem in rows:
        in_comment = not any(
            kind[offset + i] != lean_lexer.COMMENT and not char.isspace()
            for i, char in enumerate(line))
        offset += len(line)
        yield line_nr, line, *rem, in_comment

_CHAR_LITERAL_RE = re.compile(r"'(?:\\(?:[\\\"'nrt]|x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4})|[^\\])'")
_RAW_STRING_RE = re.compile(r'r(#*)"')
# A numeric literal directly before an `r` ends its token, so `1r"…"`,
# `1e5r"…"`, and `0x1r"…"` really do open a raw string (mirrors the number
# token in scripts/lean_lexer.py). An identifier ending in `r` does not.
_NUMBER_TAIL_RE = re.compile(
    r"(?:0[xX][0-9A-Fa-f_]*|0[bB][01_]*|0[oO][0-7_]*"
    r"|[0-9][0-9_]*(?:\.[0-9][0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?)\Z"
)


def _raw_string_opener(line, i):
    """Whether the `r` at `i` starts a raw string rather than ending a name."""
    if i == 0:
        return True
    prev = line[i - 1]
    if not (prev.isalnum() or prev in "_'!?"):
        return True
    if prev.isdigit():
        match = _NUMBER_TAIL_RE.search(line[:i])
        if match and (match.start() == 0
                      or not (line[match.start() - 1].isalnum()
                              or line[match.start() - 1] in "_'!?.`")):
            return True
    return False


def annotate_strings(enumerate_lines):
    """
    Take a list of tuples of enumerated lines of the form
    (line_number, line, ...)
    and return a list of
    (line_number, line, ..., True/False)
    where lines have True attached when they are in strings.

    The scan is lexical, not a quote count: a `"` inside a `--` line
    comment, a `/- ... -/` block comment (nested), a character literal
    (`'"'`), or a raw string does not open or close a string literal.
    Counting those quotes flipped the state, so a forbidden `set_option`
    after such a line was classified as string text and escaped ERR_OPT.
    A line is flagged when it starts inside a string or contains string
    delimiters/content, so checks skip it as before.
    """
    in_string = False
    raw_hashes = None  # hashes of an open raw string, if any
    comment_depth = 0
    for line_nr, line, *rem in enumerate_lines:
        flagged = in_string or raw_hashes is not None
        i = 0
        while i < len(line):
            if raw_hashes is not None:
                close = '"' + raw_hashes
                j = line.find(close, i)
                if j < 0:
                    i = len(line)
                else:
                    raw_hashes = None
                    i = j + len(close)
                continue
            if in_string:
                if line[i] == "\\":
                    i += 2
                elif line[i] == '"':
                    in_string = False
                    i += 1
                else:
                    i += 1
                continue
            if comment_depth:
                if line.startswith("/-", i):
                    comment_depth += 1
                    i += 2
                elif line.startswith("-/", i):
                    comment_depth -= 1
                    i += 2
                else:
                    i += 1
                continue
            if line.startswith("--", i):
                break
            if line.startswith("/-", i):
                comment_depth = 1
                i += 2
                continue
            raw = _RAW_STRING_RE.match(line, i) if line[i] == "r" else None
            if raw and _raw_string_opener(line, i):
                raw_hashes = raw.group(1)
                flagged = True
                i = raw.end()
                continue
            if line[i] == '"':
                in_string = True
                flagged = True
                i += 1
                continue
            char = _CHAR_LITERAL_RE.match(line, i) if line[i] == "'" else None
            i = char.end() if char else i + 1
        yield line_nr, line, *rem, flagged

def _set_option_prefix(line):
    """First component of the option named by a `set_option` line, or ''.

    A comment between the keyword and the option is whitespace to Lean's
    parser, and a quoted component (`«pp».all`) is the same name as the
    plain one; splitting on whitespace and comparing verbatim missed both.
    """
    stripped = line.strip()
    if not stripped.startswith('set_option'):
        return ''
    i = len('set_option')
    if i < len(stripped) and (stripped[i].isalnum() or stripped[i] in "_'!?"):
        return ''  # a longer identifier, not the command
    while i < len(stripped):
        if stripped[i].isspace():
            i += 1
        elif stripped.startswith('--', i):
            return ''  # the option, if any, is on a later line
        elif stripped.startswith('/-', i):
            depth, i = 1, i + 2
            if i < len(stripped) and stripped[i] in '-!':
                i += 1  # doc comment body starts after `/--` / `/-!`
            while depth and i < len(stripped):
                if stripped.startswith('/-', i):
                    depth, i = depth + 1, i + 2
                elif stripped.startswith('-/', i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                return ''
        else:
            break
    if i >= len(stripped):
        return ''
    if stripped[i] == '«':
        close = stripped.find('»', i + 1)
        return stripped[i + 1:close] if close >= 0 else ''
    match = re.match(r'[^\s.]+', stripped[i:])
    return match.group(0) if match else ''


def _code_lines(lines):
    """Keep live code at its original offsets and preserve physical line boundaries."""
    # Some callers pass splitlines() without terminators. A missing LF
    # must not let a -- comment swallow the next row.
    text = "".join(line if line.endswith("\n") else line + "\n" for _, line in lines)
    reading = lean_lexer.lex(text)
    kind = reading.kind
    for a, b in reading.quoted:
        kind[a:b] = bytes([lean_lexer.LITERAL]) * (b - a)
    # A literal is an operand. Treating it as whitespace would misread
    # 'by "s"' as an isolated 'by', or '"s";' as a spaced semicolon.
    offset = 0
    for _, line in lines:
        yield "".join(
            char if k == lean_lexer.CODE else " " if k == lean_lexer.COMMENT else "_"
            for char, k in zip(line, kind[offset:offset + len(line)]))
        offset += len(line) + (not line.endswith("\n"))


def set_option_check(lines, path):
    errors = []
    newlines = []
    rows = list(lines)
    for (line_nr, line), code in zip(rows, _code_lines(rows)):
        stripped = code.lstrip()
        if stripped.startswith("set_option"):
            option_prefix = _set_option_prefix(line[len(code) - len(stripped):])
            # forbidden options: pp, profiler, trace
            if option_prefix in {'pp', 'profiler', 'trace'}:
                errors += [(ERR_OPT, line_nr, path)]
                # skip adding this line to newlines so that we suggest removal
                continue
        newlines.append((line_nr, line))
    return errors, newlines

def line_endings_check(lines, path):
    errors = []
    newlines = []
    for line_nr, line in lines:
        if "\r\n" in line:
            errors += [(ERR_WIN, line_nr, path)]
            line = line.replace("\r\n", "\n")
        terminator = "\n" if line.endswith("\n") else "\r" if line.endswith("\r") else ""
        body = line[:-len(terminator)] if terminator else line
        if body.endswith((" ", "\t")):
            errors += [(ERR_TWS, line_nr, path)]
            line = body.rstrip(" \t") + terminator
        newlines.append((line_nr, line))
    return errors, newlines

def four_spaces_in_second_line(lines, path):
    # the first line break
    errors = []
    if not lines:
        return errors, []
    # We never alter the first line, as it does not occur as next_line in the iteration over the
    # zipped lines below, hence we add it here
    newlines = [lines[0]]
    annotated_lines = list(annotate_comments(lines))
    for (_, line, is_comment), (next_line_nr, next_line, _) in zip(annotated_lines,
                                                                   annotated_lines[1:]):
        # Check if the current line matches "(lemma|theorem) .* :"
        new_next_line = next_line
        if (not is_comment) and re.search(r"^(protected )?(def|lemma|theorem) (?!.*:=).*(where)?$",
                                          line):
            # Calculate the number of spaces before the first non-space character in the next line
            stripped_next_line = next_line.lstrip()
            if not (next_line == '\n' or next_line.startswith("#") or stripped_next_line.startswith("--")):
                num_spaces = len(next_line) - len(stripped_next_line)
                # The match with "| " could potentially match with a different usage of the same
                # symbol, e.g. some sort of norm. In that case a space is not necessary, so
                # looking for "| " should be enough.
                if stripped_next_line.startswith("| ") or line.endswith("where\n"):
                    # Check and fix if the number of leading space is not 2
                    if num_spaces != 2:
                        errors += [(ERR_IND, next_line_nr, path)]
                        new_next_line = ' ' * 2 + stripped_next_line
                # Check and fix if the number of leading spaces is not 4
                else:
                    if num_spaces != 4:
                        errors += [(ERR_IND, next_line_nr, path)]
                        new_next_line = ' ' * 4 + stripped_next_line
        newlines.append((next_line_nr, new_next_line))
    return errors, newlines

flexible_tactics = ["rfl", "ring", "aesop", "norm_num", "positivity", "abel", "omega", "linarith", "nlinarith"]

def nonterminal_simp_check(lines, path):
    errors = []
    newlines = []
    if not lines:
        return errors, newlines
    annotated_lines = list(annotate_comments(lines))
    for (line_nr, line, is_comment), (_, next_line, _) in zip(annotated_lines,
                                                              annotated_lines[1:]):
        # Check if the current line matches whitespace followed by "simp"
        new_line = line
        # catch all possible simp invocations. Adding this will require more initial cleanup or
        # nolint.
        if (not is_comment) and re.search(r"^\s*simp$", line):
            # Calculate the number of spaces before the first non-space character in the line
            num_spaces = len(line) - len(line.lstrip())
            # Calculate the number of spaces before the first non-space character in the next line
            stripped_next_line = next_line.lstrip()

            if not (next_line == '\n' or next_line.startswith("#") or stripped_next_line.startswith("--") or re.search(r"(?<![\w'])(?:" + "|".join(flexible_tactics) + r")(?![\w'])", next_line)):
                num_next_spaces = len(next_line) - len(stripped_next_line)
                # Check if the number of leading spaces is the same
                if num_spaces == num_next_spaces:
                    # If so, the simp is nonterminal
                    errors += [(ERR_NSP, line_nr, path)]
                    new_line = line.replace("simp", "simp?")
        newlines.append((line_nr, new_line))
    newlines.append(lines[-1])
    return errors, newlines

def long_lines_check(lines, path):
    errors = []
    for line_nr, line in lines:
        if "http" in line or "#align" in line:
            continue
        if len(line.rstrip("\r\n")) > 100:
            errors += [(ERR_LIN, line_nr, path)]
    return errors, lines

def is_module_line(line):
    """Match the bare module header, allowing trailing Lean comments."""
    if not line.lstrip().startswith("module"):
        return False
    # Preserve literals and code, including any command after a nested
    # block comment. The shared lexer handles glued and wrapped comments.
    comment = lean_lexer.lex(line).comment_mask()
    return "".join(c for c, masked in zip(line, comment) if not masked).strip() == "module"


def _header_words(line):
    words = []
    for word in line.split():
        for keyword in ("import", "all"):
            if word.startswith(keyword + "«"):
                words.append(keyword)
                word = word[len(keyword):]
                break
        words.append(word)
    while words and words[0] in ("module", "prelude", "public", "meta"):
        words = words[1:]
    return words

def import_only_check(lines, path):
    for _, line, is_comment in annotate_comments(lines):
        if is_comment:
            continue
        imports = _header_words(line)
        if not imports or is_module_line(line):
            continue
        if imports and imports[0] == "#align_import":
            continue
        if not imports or imports[0] != "import":
            return False
    return True

def _module_docstring_offset(text, kind):
    """Offset of the first real ``/-!`` opener, or None.

    The opener may be glued to its body (``/-!Doc -/`` is a module
    docstring), but a ``/-!`` inside a block comment or a string is
    not one: the lexer's per-character kind excludes string text, and
    tracking comment depth excludes nested openers. A declaration
    docstring (``/--``) opens a comment whose body starts after the
    extra ``-``, so an overlapping ``-/`` does not close it.
    """
    depth = 0
    i = 0
    while i < len(text) - 1:
        if kind[i] != lean_lexer.COMMENT:
            i += 1
            continue
        pair = text[i:i + 2]
        if depth == 0 and pair == "--":
            newline = text.find("\n", i)
            if newline == -1:
                break
            i = newline + 1
        elif pair == "/-":
            if depth == 0 and text[i + 2:i + 3] == "!":
                return i
            depth += 1
            i += 2
            if text[i:i + 1] in ("-", "!"):
                i += 1
        elif pair == "-/" and depth:
            depth -= 1
            i += 2
        else:
            i += 1
    return None


def regular_check(lines, path):
    lines = list(lines)
    # Judge the header on live code (comment text blanked by the
    # shared lexer), not raw whitespace tokens: a glued line comment
    # (``--note``), a plain block comment, or a glued module
    # docstring (``/-!Doc -/``) between the imports and the docstring
    # read as code, so a present docstring was reported ERR_MOD
    # ("missing, or too late") before the check ever reached it.
    text = "".join(line for _, line in lines)
    kind = lean_lexer.lex(text).kind
    doc_offset = _module_docstring_offset(text, kind)
    line_starts = []
    offset = 0
    for _, line in lines:
        line_starts.append(offset)
        offset += len(line)
    errors = []
    copy_started = False
    copy_done = False
    copy_start_line_nr = 1
    copy_lines = ""
    for index, (line_nr, line) in enumerate(lines):
        if not copy_started and line == "\n":
            errors += [(ERR_COP, copy_start_line_nr, path)]
            continue
        if not copy_started and line == "/-\n":
            copy_started = True
            copy_start_line_nr = line_nr
            continue
        if not copy_started:
            errors += [(ERR_COP, line_nr, path)]
        if copy_started and not copy_done:
            copy_lines += line
            if "Author" in line:
                # Validating names is not a reasonable thing to do,
                # so we just look for the two common variations:
                # using ' and ' between names, and a '.' at the end of line.
                if ((not line.startswith("Authors: ")) or
                    ("  " in line) or
                    (" and " in line) or
                    (line[-2] == '.')):
                    errors += [(ERR_AUT, line_nr, path)]
            if line == "-/\n":
                if ((not "Copyright" in copy_lines) or
                    (not "Apache" in copy_lines) or
                    (not "Authors: " in copy_lines)):
                    errors += [(ERR_COP, copy_start_line_nr, path)]
                copy_done = True
            continue
        if copy_done and line == "\n":
            continue
        start = line_starts[index]
        if doc_offset is not None and start <= doc_offset < start + len(line):
            # The docstring is present; it is only "too late" when
            # live code other than imports precedes it on its line.
            prefix = "".join(
                " " if char_kind == lean_lexer.COMMENT else char
                for char, char_kind in zip(
                    line[:doc_offset - start], kind[start:doc_offset]))
            words = _header_words(prefix)
            if words and words[0] not in ("import", "#align_import", "module"):
                errors += [(ERR_MOD, line_nr, path)]
            break
        live = "".join(
            " " if char_kind == lean_lexer.COMMENT else char
            for char, char_kind in zip(line, kind[start:start + len(line)]))
        words = _header_words(live)
        if not words or is_module_line(line):
            continue
        # Module-system headers spell imports `public import` /
        # `meta import` (as banned_import_check already knows); only a
        # bare `import` was accepted here, so the `module` line itself
        # read as a missing module docstring.
        if words[0] != "import" and words[0] != "#align_import":
            errors += [(ERR_MOD, line_nr, path)]
            break
    return errors, lines

def module_components(module):
    # Split on dots outside «…»: `«Mathlib».Tactic` has the components of
    # Mathlib.Tactic, while the single quoted component `«Mathlib.Tactic»`
    # is a different name.
    parts = []
    current = ""
    quoted = False
    for char in module:
        if char == "«":
            quoted = True
        elif char == "»":
            quoted = False
        elif char == "." and not quoted:
            parts.append(current)
            current = ""
        else:
            current += char
    parts.append(current)
    return () if quoted else tuple(parts)


# A Lean `import` command's module list continues on following lines
# until the next command starts, so a module name may sit on a line
# that does not itself start with `import`. _NEXT_COMMAND matches a
# line that starts a new command (ending the list); _MODULE_TOKEN
# matches one module name, allowing «quoted» components.
_NEXT_COMMAND = re.compile(
    r'(?:@\[|(?:public|meta|import|open|namespace|end|section|theorem|lemma|def|axiom|'
    r'opaque|abbrev|noncomputable|private|protected|instance|example|inductive|'
    r'structure|class|coinductive|mutual|variable|variables|universe|universes|prelude|module|set_option|#|'
    r'attribute|export|deriving|syntax|macro_rules|scoped|local|notation|notation3|macro|elab|elab_rules|infixl|infixr|infix|prefix|postfix|initialize|builtin_initialize|'
    r'unsafe|partial|nonrec|alias|declare_syntax_cat|simproc|seal|unseal|include|omit|add_decl_doc)\b)')
_MODULE_TOKEN = re.compile(r'(?:[^\s.«»]+|«[^»]*»)(?:\.(?:[^\s.«»]+|«[^»]*»))*')


def banned_import_check(lines, path):
    in_import = False
    errors = []
    for line_nr, line, is_comment in annotate_comments(lines):
        if is_comment:
            continue
        imports = line.split()
        if not imports or is_module_line(line):
            continue
        stripped = _header_words(line)
        if not stripped:
            continue
        if stripped and stripped[0] == "import":
            in_import = True
            modules = stripped[1:]
        elif (in_import and not _NEXT_COMMAND.match(line.lstrip())
                and all(_MODULE_TOKEN.fullmatch(token)
                        for token in imports)):
            modules = imports
        else:
            break
        # `modules` was set by the import/continuation branch above.
        if modules[:1] == ["all"]:
            modules = modules[1:]
        # A comment names no imports, including one glued to a module
        # name (`import Mathlib.Tactic--note` is valid Lean) and a spaced
        # block comment between modules (`import Foo /- c -/ Bar`): the
        # modules after it are still imports. Comment markers inside a
        # quoted component are part of the name. Scan the joined list so
        # a block comment's depth carries across its tokens.
        cleaned = []
        current = ""
        quoted = False
        depth = 0
        text = " ".join(modules)
        index = 0
        while index < len(text):
            pair = text[index : index + 2]
            char = text[index]
            if depth:
                if pair == "/-":
                    depth += 1
                    index += 2
                elif pair == "-/":
                    depth -= 1
                    index += 2
                else:
                    index += 1
                continue
            if quoted:
                current += char
                quoted = char != "»"
                index += 1
            elif char == "«":
                quoted = True
                current += char
                index += 1
            elif pair == "--":
                break
            elif pair == "/-":
                if current:
                    cleaned.append(current)
                    current = ""
                depth = 1
                index += 2
                # A doc comment's body starts after `/--` / `/-!`, so an
                # overlapping `-/` does not close it.
                if index < len(text) and text[index] in "-!":
                    index += 1
            elif char.isspace():
                if current:
                    cleaned.append(current)
                    current = ""
                index += 1
            else:
                current += char
                index += 1
        if current:
            cleaned.append(current)
        modules = cleaned
        reported = set()
        for module in modules:
            components = module_components(module)
            if components == ("Mathlib", "Tactic"):
                code = ERR_TAC
            elif components[:1] == ("Lake",):
                code = ERR_TAC2
            else:
                continue
            if code not in reported:
                reported.add(code)
                errors += [(code, line_nr, path)]
    return errors, lines

def isolated_by_dot_semicolon_check(lines, path):
    errors = []
    newlines = []
    rows = list(lines)
    for (line_nr, line), code in zip(rows, _code_lines(rows)):
        if code.strip() == "by":
            # We excuse those "by"s following a comma or ", fun ... =>", since generally hanging "by"s
            # should not be used in the second or later arguments of a tuple/anonymous constructor
            # See https://github.com/leanprover-community/mathlib4/pull/3825#discussion_r1186702599
            # A `by` on line 1 has no previous line: `lines[line_nr - 2]`
            # would wrap to the file's last line and wrongly excuse it.
            prev_line = rows[line_nr - 2][1].rstrip() if line_nr > 1 else ""
            if not prev_line.endswith(",") and not re.search(", fun [^,]* (=>|↦)$", prev_line):
                errors += [(ERR_IBY, line_nr, path)]
        if code.strip() in (".", "·"):
            errors += [(ERR_DOT, line_nr, path)]
        elif code.lstrip().startswith(". "):
            errors += [(ERR_DOT, line_nr, path)]
            dot = len(code) - len(code.lstrip())
            line = line[:dot] + "·" + line[dot + 1:]
        # Only remove actual spaces before live semicolons. Blanked
        # comments must not make a closing slash eligible for removal.
        spaces = [m.start() for m in re.finditer(" ;", code) if line[m.start()] == " "]
        if spaces:
            errors += [(ERR_SEM, line_nr, path)]
            for space in reversed(spaces):
                line = line[:space] + line[space + 1:]
        if code.lstrip().startswith(":"):
            errors += [(ERR_CLN, line_nr, path)]
        newlines.append((line_nr, line))
    return errors, newlines

def left_arrow_check(lines, path):
    errors = []
    newlines = []
    for line_nr, line, is_comment, in_string in annotate_strings(annotate_comments(lines)):
        if is_comment or in_string:
            newlines.append((line_nr, line))
            continue
        # Allow "←" to be followed by "%" or "`", but not by "`(" or "``(" (since "`()" and "``()"
        # are used for syntax quotations). Otherwise, insert a space after "←".
        new_line = re.sub(r'←(?:(?=``?\()|(?![%`]))(\S)', r'← \1', line)
        if new_line != line:
            errors += [(ERR_ARR, line_nr, path)]
        newlines.append((line_nr, new_line))
    return errors, newlines

def adaptation_note_check(lines, path):
    errors = []
    for line_nr, line in lines:
        # We make this shorter to catch "Adaptation note", "adaptation note" and a missing colon.
        if "daptation note" in line:
            errors += [(ERR_ADN, line_nr, path)]
    return errors, lines

def output_message(path, line_nr, code, msg):
    if len(exceptions) == 0:
        # we are generating a new exceptions file
        # filename first, then line so that we can call "sort" on the output
        print(f"{path} : line {line_nr} : {code} : {msg}")
    else:
        if code.startswith("ERR"):
            msg_type = "error"
        if code.startswith("WRN"):
            msg_type = "warning"
        # We are outputting for github. We duplicate path, line_nr and code,
        # so that they are also visible in the plaintext output.
        print(f"::{msg_type} file={path},line={line_nr},code={code}::{path}:{line_nr} {code}: {msg}")

def format_errors(errors):
    global new_exceptions
    for errno, line_nr, path in errors:
        if (errno, path.resolve(), None) in exceptions:
            continue
        new_exceptions = True
        if errno == ERR_COP:
            output_message(path, line_nr, "ERR_COP", "Malformed or missing copyright header")
        if errno == ERR_MOD:
            output_message(path, line_nr, "ERR_MOD", "Module docstring missing, or too late")
        if errno == ERR_LIN:
            output_message(path, line_nr, "ERR_LIN", "Line has more than 100 characters")
        if errno == ERR_OPT:
            output_message(path, line_nr, "ERR_OPT", "Forbidden set_option command")
        if errno == ERR_AUT:
            output_message(path, line_nr, "ERR_AUT", "Authors line should look like: 'Authors: Jean Dupont, Иван Иванович Иванов'")
        if errno == ERR_TAC:
            output_message(path, line_nr, "ERR_TAC", "Files in mathlib cannot import the whole tactic folder")
        if errno == ERR_TAC2:
            output_message(path, line_nr, "ERR_TAC2", "In the past, importing 'Lake' in mathlib has led to dramatic slow-downs of the linter (see e.g. mathlib4#13779). Please consider carefully if this import is useful and make sure to benchmark it. If this is fine, feel free to allow this linter.")
        if errno == ERR_IBY:
            output_message(path, line_nr, "ERR_IBY", "Line is an isolated 'by'")
        if errno == ERR_DOT:
            output_message(path, line_nr, "ERR_DOT", "Line is an isolated focusing dot or uses . instead of ·")
        if errno == ERR_SEM:
            output_message(path, line_nr, "ERR_SEM", "Line contains a space before a semicolon")
        if errno == ERR_WIN:
            output_message(path, line_nr, "ERR_WIN", "Windows line endings (\\r\\n) detected")
        if errno == ERR_TWS:
            output_message(path, line_nr, "ERR_TWS", "Trailing whitespace detected on line")
        if errno == ERR_CLN:
            output_message(path, line_nr, "ERR_CLN", "Put : and := before line breaks, not after")
        if errno == ERR_IND:
            output_message(path, line_nr, "ERR_IND", "If the theorem/def statement requires multiple lines, indent it correctly (4 spaces or 2 for `|`)")
        if errno == ERR_ARR:
            output_message(path, line_nr, "ERR_ARR", "Missing space after '←'.")
        if errno == ERR_NSP:
            output_message(path, line_nr, "ERR_NSP", "Non-terminal simp. Replace with `simp?` and use the suggested output")
        if errno == ERR_ADN:
            output_message(path, line_nr, "ERR_ADN", 'Found the string "Adaptation note:", please use the #adaptation_note command instead')

def lint(path, fix=False):
    global new_exceptions
    with path.open(encoding="utf-8", newline="") as f:
        # We enumerate the lines so that we can report line numbers in the error messages correctly
        # we will modify lines as we go, so we need to keep track of the original line numbers
        lines = f.readlines()
        enum_lines = enumerate(lines, 1)
        newlines = enum_lines
        for error_check in [line_endings_check,
                            four_spaces_in_second_line,
                            long_lines_check,
                            isolated_by_dot_semicolon_check,
                            set_option_check,
                            #left_arrow_check,
                            adaptation_note_check,
                            nonterminal_simp_check]:
            errs, newlines = error_check(newlines, path)
            format_errors(errs)

        if not import_only_check(newlines, path):
            # Check for too long files: either longer than 1500 lines, or not covered by an exception.
            # Each exception contains a "watermark". If the file is longer than that, we also complain.
            if len(lines) > 1500:
                ex = [e for e in exceptions if e[0] == ERR_NUM_LIN and e[1] == path.resolve()]
                if ex:
                    (_ERR_NUM, _path, watermark) = list(ex)[0]
                    assert int(watermark) > 500 # protect against parse error
                    is_too_long = len(lines) > int(watermark)
                else:
                    is_too_long = True
                if is_too_long:
                    new_exceptions = True
                    # add up to 200 lines of slack, so simple PRs don't trigger this right away
                    watermark = len(lines) // 100 * 100 + 200
                    output_message(path, 1, "ERR_NUM_LIN", f"{watermark} file contains {len(lines)} lines, try to split it up")
            errs, newlines = regular_check(newlines, path)
            format_errors(errs)
            errs, newlines = banned_import_check(newlines, path)
            format_errors(errs)
    # if we haven't been asked to fix errors, or there are no errors or no fixes, we're done
    if fix and new_exceptions and enum_lines != newlines:
        path.with_name(path.name + '.bak').write_text("".join(l for _,l in newlines), encoding = "utf8")
        shutil.move(path.with_name(path.name + '.bak'), path)

if __name__ == "__main__":
    # Only --fix is defined. A repeated --fix was silently collapsed and
    # an unknown option such as --fi was treated as a filename, so a
    # mistyped flag linted (or, with --fix, rewrote) files under a mode
    # the caller never asked for instead of failing as a usage error.
    unknown = [arg for arg in sys.argv[1:]
               if arg.startswith("--") and arg != "--fix"]
    if unknown or sys.argv.count("--fix") > 1:
        print("Usage: lint-style.py [--fix] <file.lean>...", file=sys.stderr)
        if unknown:
            print(f"lint-style.py: unrecognized argument: {unknown[0]}",
                  file=sys.stderr)
        else:
            print("lint-style.py: --fix may only be given once", file=sys.stderr)
        exit(2)
    fix = "--fix" in sys.argv
    argv = [arg for arg in sys.argv[1:] if arg != "--fix"]
    if not argv:
        # The wrappers pipe the selected files through xargs, which runs
        # this once even for an empty selection; exiting 0 there linted
        # nothing and passed the style gate vacuously.
        print("Usage: lint-style.py [--fix] <file.lean>...", file=sys.stderr)
        exit(2)

    try:
        for filename in argv:
            lint(Path(filename), fix=fix)
    except Exception:
        # A crash must not masquerade as "style errors found" (exit 1):
        # update-style-exceptions.sh accepts 1 as a complete baseline
        # regeneration, so a traceback here silently truncated it.
        traceback.print_exc()
        exit(3)

    if new_exceptions:
        exit(1)
