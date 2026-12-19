#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check ArkLib documentation integrity.

Checks:
1. `CLAUDE.md` is a symlink to `AGENTS.md`, including Git text checkouts
2. Local markdown links and images in maintained documentation resolve, including
   `#anchor` fragments naming a heading in the target document
3. No Markdown files remain under ArkLib
4. The documentation toolchain matches Lean

Exit code 0 if all checks pass, 1 otherwise.
"""

from __future__ import annotations

import html
import re
import string
import subprocess
import unicodedata
import sys
import tomllib
from pathlib import Path
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parent.parent
CLAUDE_PATH = REPO_ROOT / "CLAUDE.md"
AGENTS_PATH = REPO_ROOT / "AGENTS.md"

# Images are links with a `!` prefix; their local targets must resolve too.
# Link text may be empty (`[](target)`); the target is still checked.
# Link text may hold balanced brackets (`[see [1]](target)`), and a badge
# nests a whole image link inside a link (`[![alt](img)](target)`), whose
# outer destination is the one readers follow. `link_targets` therefore
# scans bracket balance instead of matching one regex level: the regex
# could not cross the inner `](`, so only the image was checked and a
# broken badge target passed the gate.
# Reference-style definitions (`[label]: destination "optional title"`), whose
# destination may sit on the next line. Footnote definitions (`[^label]: ...`)
# are not links, so their first word is not a destination.
REFERENCE_LINK_RE = re.compile(
    # The label must sit immediately after the container marker: inline
    # code is blanked to spaces before this runs, so allowing extra
    # spaces would turn prose like "- `name` [L]: for ..." into a
    # definition once the code span is blanked.
    r"(?m)^ {0,3}(?:> ?)*(?:[-+*] |\d{1,9}[.)] )?"
    r"\[(?!\^)([^\]\n]+)\]:[ \t]*(?:\r?\n[ \t]*)?(<[^>\n]*>|\S+)")


def link_targets(text: str) -> list[str]:
    """Destinations of inline Markdown links and images in `text`.

    CommonMark lets a destination hold balanced parentheses
    (``[x](file_(1).md)``) and backslash-escaped ones (``[x](file_\\(1\\).md)``);
    a ``[^)]+`` capture stops at the first ``)`` and reports the existing file
    as broken. Scan for the matching close paren instead; an unterminated
    destination is not a link and is skipped. The returned text may still hold
    an optional link title, which `resolve_link` strips.
    """
    targets: list[str] = []
    # Every `](` that closes an open bracket starts a destination: the
    # inner image of a badge and the badge's outer link both qualify,
    # while a `](` with no unmatched `[` before it is plain text.
    opens: list[int] = []
    starts: list[int] = []
    i = 0
    while i < len(text):
        c = text[i]
        if c == "\\":
            i += 2
            continue
        if c == "[":
            opens.append(i)
        elif c == "]" and opens:
            opens.pop()
            if text[i + 1:i + 2] == "(":
                starts.append(i + 2)
        i += 1
    for start in starts:
        end = _link_destination_end(text, start)
        if end is None:
            depth = 1
            i = start
            while i < len(text) and depth:
                c = text[i]
                if c == "\\":
                    i += 2
                    continue
                if c == "(":
                    depth += 1
                elif c == ")":
                    depth -= 1
                i += 1
            if depth == 0:
                targets.append(text[start:i - 1])
        else:
            targets.append(text[start:end])
    return targets


def _link_destination_end(text: str, start: int) -> int | None:
    i = start
    while i < len(text) and text[i] in " \t\n":
        i += 1
    if i < len(text) and text[i] == "<":
        i += 1
        while i < len(text) and text[i] not in ">\n":
            i += 2 if text[i] == "\\" else 1
        if i >= len(text) or text[i] != ">":
            return None
        i += 1
    elif i < len(text) and text[i] not in "\"'":
        depth = 0
        while i < len(text) and text[i] not in " \t\n":
            c = text[i]
            if c == "\\":
                i += 2
                continue
            if c == "(":
                depth += 1
            elif c == ")":
                if depth == 0:
                    break
                depth -= 1
            i += 1
        if depth:
            return None
    while i < len(text) and text[i] in " \t\n":
        i += 1
    if i < len(text) and text[i] in "\"'(":
        closer = ")" if text[i] == "(" else text[i]
        i += 1
        while i < len(text) and text[i] != closer:
            if closer == ")" and text[i] == "(":
                return None
            i += 2 if text[i] == "\\" else 1
        if i >= len(text):
            return None
        i += 1
        while i < len(text) and text[i] in " \t\n":
            i += 1
    if i < len(text) and text[i] == ")":
        return i
    return None


HTML_URL_ATTRIBUTES = {
    "a": ("href",),
    "area": ("href",),
    "audio": ("src",),
    "blockquote": ("cite",),
    "del": ("cite",),
    "embed": ("src",),
    "iframe": ("src",),
    "image": ("href", "xlink:href"),
    "img": ("src", "srcset"),
    "input": ("src",),
    "ins": ("cite",),
    "link": ("href",),
    "object": ("data",),
    "q": ("cite",),
    "script": ("src",),
    "source": ("src", "srcset"),
    "track": ("src",),
    "use": ("href", "xlink:href"),
    "video": ("src", "poster"),
}
HTML_TAG_RE = re.compile(
    r"<(" + "|".join(HTML_URL_ATTRIBUTES) + r")(?=[\s/>])"
    r"((?:[^>\"']|\"[^\"]*\"|'[^']*')*)>", re.IGNORECASE)
HTML_ATTRIBUTE_RE = re.compile(
    r"""([^\s/>=]+)(?:\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+)))?""")


def _srcset_targets(value: str) -> list[str]:
    targets: list[str] = []
    index = 0
    while index < len(value):
        while index < len(value) and value[index] in " \t\r\n,":
            index += 1
        if index >= len(value):
            break
        start = index
        while index < len(value) and value[index] not in " \t\r\n":
            index += 1
        url = value[start:index]
        if url.endswith(","):
            url = url.rstrip(",")
            if url:
                targets.append(url)
            continue
        while index < len(value) and value[index] != ",":
            index += 1
        if url:
            targets.append(url)
    return targets


def _css_escape(value: str, index: int) -> tuple[str, int]:
    """Decode the CSS escape at ``value[index] == '\\\\'``."""
    index += 1
    if index >= len(value):
        return "", index
    if value[index] in "\r\n\f":
        # An escaped newline is not a valid CSS escape.
        return "", index + 1
    digits = ""
    while index < len(value) and len(digits) < 6 \
            and value[index] in "0123456789abcdefABCDEF":
        digits += value[index]
        index += 1
    if digits:
        if index < len(value) and value[index] in " \t\r\n\f":
            index += 2 if value[index:index + 2] == "\r\n" else 1
        code = int(digits, 16)
        if code == 0 or code > 0x10FFFF or 0xD800 <= code <= 0xDFFF:
            return "\ufffd", index
        return chr(code), index
    return value[index], index + 1


def _css_url_targets(value: str) -> list[str]:
    """``url(...)`` destinations in a CSS declaration value.

    A ``url(...)`` inside a CSS comment or a quoted string (for
    example ``content: "url(x.png)"``) fetches nothing, so the scan
    skips comments and strings instead of matching them as targets.
    """
    targets: list[str] = []
    index = 0
    while index < len(value):
        if value.startswith("/*", index):
            end = value.find("*/", index + 2)
            index = len(value) if end == -1 else end + 2
            continue
        char = value[index]
        if char in "\"'":
            index += 1
            while index < len(value) and value[index] != char:
                index += 2 if value[index] == "\\" else 1
            index += 1
            continue
        if value[index:index + 4].lower() != "url(" or (
                index and (value[index - 1].isalnum()
                           or value[index - 1] in "-_")):
            index += 1
            continue
        index += 4
        while index < len(value) and value[index] in " \t\r\n\f":
            index += 1
        target = ""
        valid = True
        if index < len(value) and value[index] in "\"'":
            quote = value[index]
            index += 1
            while index < len(value) and value[index] != quote:
                if value[index] == "\\":
                    decoded, index = _css_escape(value, index)
                    target += decoded
                elif value[index] in "\r\n\f":
                    valid = False
                    break
                else:
                    target += value[index]
                    index += 1
            index += 1  # closing quote (or past the end)
        else:
            while index < len(value) and value[index] != ")":
                if value[index] == "\\":
                    decoded, index = _css_escape(value, index)
                    target += decoded
                elif value[index] in " \t\r\n\f":
                    # Whitespace may only trail an unquoted url; a
                    # second token makes the declaration invalid and
                    # the browser drops it without fetching anything.
                    rest = value[index:].lstrip(" \t\r\n\f")
                    if not rest.startswith(")"):
                        valid = False
                    index = len(value) - len(rest)
                    break
                elif value[index] in "\"'(":
                    valid = False
                    break
                else:
                    target += value[index]
                    index += 1
        while index < len(value) and value[index] in " \t\r\n\f":
            index += 1
        if valid and target and index < len(value) and value[index] == ")":
            targets.append(target)
        index += 1
    return targets


def html_link_targets(text: str) -> list[str]:
    """Destinations of raw HTML links and embedded assets in ``text``.

    Raw HTML is rendered Markdown, so ``<a href="guide.md">``,
    ``<img src="diagram.png">``, ``<script src="app.js">`` and
    ``<source srcset="wide.png 2x">`` name local files exactly as
    their Markdown spellings do; checking only the Markdown forms
    (or only ``a``/``img``) let a broken HTML destination pass the
    gate. Attribute values are entity-decoded, as a browser reads
    them, and a repeated attribute keeps its first value.
    """
    targets: list[str] = []
    for tag, attributes in HTML_TAG_RE.findall(text):
        wanted = HTML_URL_ATTRIBUTES[tag.lower()]
        seen: set[str] = set()
        for match in HTML_ATTRIBUTE_RE.finditer(attributes):
            name = match[1].lower()
            if name not in wanted or name in seen:
                continue
            seen.add(name)
            value = next((group for group in match.groups()[1:]
                          if group is not None), None)
            if value is None:
                continue
            value = html.unescape(value)
            if name == "srcset":
                targets.extend(_srcset_targets(value))
            else:
                targets.append(value)
    # An inline style fetches its url(...) destinations when the page
    # renders, on any element; checking only href/src-style attributes
    # let a broken <div style="background:url(missing.png)"> pass.
    for _tag, attributes in HTML_TAG_WITH_ATTRS_RE.findall(text):
        for match in HTML_ATTRIBUTE_RE.finditer(attributes):
            if match[1].lower() != "style":
                continue
            value = next((group for group in match.groups()[1:]
                          if group is not None), None)
            if value:
                targets.extend(_css_url_targets(html.unescape(value)))
            break  # a repeated attribute keeps its first value
    return targets


FENCE_START_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")


QUOTE_MARKER_RE = re.compile(r" {0,3}>[ \t]?")


def quote_body(line: str, limit: int | None = None) -> tuple[int, str]:
    """Return the blockquote depth and the line with its quote markers removed."""
    depth = offset = 0
    while limit is None or depth < limit:
        marker = QUOTE_MARKER_RE.match(line, offset)
        if not marker:
            break
        depth += 1
        offset = marker.end()
    return depth, line[offset:]


THEMATIC_BREAK_RE = re.compile(
    r"^ {0,3}(?:(?:\*[ \t]*){3,}|(?:_[ \t]*){3,}|(?:-[ \t]*){3,})$")
LIST_ITEM_RE = re.compile(r"^ {0,3}(?:[-+*]|\d{1,9}[.)])[ \t]")


def _next_code_opener(line: str, cursor: int) -> int:
    """Skip backslash-escaped ticks outside code spans."""
    while (tick := line.find("`", cursor)) != -1:
        before = tick
        while before > 0 and line[before - 1] == "\\":
            before -= 1
        if (tick - before) % 2 == 0:
            return tick
        cursor = tick + 1
    return -1


def _code_span_close(text: str, width: int, start: int = 0) -> int:
    """A code span closes on a run of exactly the opening width."""
    for run in re.finditer(r"`+", text[start:]):
        if run.end() - run.start() == width:
            return start + run.start()
    return -1


def _is_block_boundary(line: str, depth: int) -> bool:
    """Whether `line` ends the paragraph a code span opened in.

    A code span is inline content: it may wrap onto following lines of
    its paragraph, but a blank line, heading, setext underline, thematic
    break, list item, fence, or a change of blockquote depth starts a
    new block whose backticks cannot close it.
    """
    line_depth, body = quote_body(line)
    if line_depth != depth:
        return True
    stripped = body.rstrip("\r\n")
    if not stripped.strip():
        return True
    if HEADING_RE.match(stripped) or SETEXT_RE.match(stripped) \
            or THEMATIC_BREAK_RE.match(stripped) or LIST_ITEM_RE.match(stripped):
        return True
    start = FENCE_START_RE.match(stripped)
    return bool(start and (start[1][0] == "~" or "`" not in start[2]))


def _find_span_close(lines: list[str], index: int,
                     width: int) -> tuple[int, int] | None:
    """Where the span opened on `lines[index]` closes on a later line."""
    depth, body = quote_body(lines[index])
    # An ATX heading is a one-line block. A literal unmatched backtick
    # in its title must not hide a real link in the next paragraph.
    if HEADING_RE.match(body.rstrip("\r\n")):
        return None
    for j in range(index + 1, len(lines)):
        if _is_block_boundary(lines[j], depth):
            return None
        close = _code_span_close(lines[j], width)
        if close != -1:
            return j, close
    return None


def _span_wraps(lines: list[str], index: int, width: int) -> bool:
    """Whether the span opened on `lines[index]` closes on a later line."""
    return _find_span_close(lines, index, width) is not None


def blank_inline_code(text: str) -> str:
    """`text` with inline code spans blanked in place (newlines kept).

    A code span may wrap across lines of its paragraph, so blanking
    only same-line spans left a link quoted inside a wrapped span to be
    checked as a real link. An unmatched backtick run is literal text:
    it blanks nothing, and a span never crosses a block boundary.
    """
    lines = text.splitlines(keepends=True)
    offsets = []
    pos = 0
    for line in lines:
        offsets.append(pos)
        pos += len(line)
    spans: list[tuple[int, int]] = []
    index = 0
    while index < len(lines):
        line = lines[index]
        cursor = 0
        while cursor < len(line):
            tick = _next_code_opener(line, cursor)
            if tick == -1:
                break
            width = 0
            while tick + width < len(line) and line[tick + width] == "`":
                width += 1
            close = _code_span_close(line, width, tick + width)
            if close != -1:
                spans.append((offsets[index] + tick,
                              offsets[index] + close + width))
                cursor = close + width
                continue
            found = _find_span_close(lines, index, width)
            if found is None:
                cursor = tick + width
                continue
            j, close = found
            spans.append((offsets[index] + tick, offsets[j] + close + width))
            index = j
            line = lines[index]
            cursor = close + width
        index += 1
    chars = list(text)
    for a, b in spans:
        for i in range(a, b):
            if chars[i] not in "\r\n":
                chars[i] = " "
    return "".join(chars)


def visible_markdown(text: str) -> str:
    """Remove comments and fenced examples without joining surrounding text.

    Fences close with the same marker and at least the opening marker's length.
    Comments inside fences are literal; fences inside comments are ignored.
    Unclosed comments and fences extend to the end of the document.
    """
    lines = text.splitlines(keepends=True)
    # YAML frontmatter (the kb paper pages all carry it) is metadata, not
    # rendered Markdown: its last line before the closing --- otherwise
    # reads as a setext heading, inventing an anchor GitHub never
    # exposes, and link-shaped values inside it are not links. Blank the
    # block, preserving line count. An unterminated block is not
    # frontmatter and stays visible.
    if lines and lines[0].rstrip("\r\n") == "---":
        for index in range(1, len(lines)):
            if lines[index].rstrip("\r\n") in ("---", "..."):
                lines = ["\n"] * (index + 1) + lines[index + 1:]
                break
    visible: list[str] = []
    fence = ""
    fence_depth = 0
    in_comment = False
    code_span_run = 0
    for index, line in enumerate(lines):
        if fence:
            depth, body = quote_body(line, fence_depth)
            if depth == fence_depth:
                if re.fullmatch(r" {0,3}" + re.escape(fence[0])
                                + "{" + str(len(fence)) + r",}[ \t]*", body.rstrip("\r\n")):
                    fence = ""
                visible.append("\n")
                continue
            # Leaving the quote also closes its fenced example.
            fence = ""

        depth, body = quote_body(line)
        start = FENCE_START_RE.match(body.rstrip("\r\n")) \
            if not in_comment and not code_span_run else None
        if start and (start[1][0] == "~" or "`" not in start[2]):
            fence = start[1]
            fence_depth = depth
            visible.append("\n")
            continue

        cursor = 0
        if code_span_run:
            # Inside a code span opened on an earlier line: a `<!--`
            # here is literal text. A blank line ends the paragraph
            # (and the span); otherwise only the matching backtick run
            # closes it, and comment stripping resumes after that run.
            if not body.strip():
                code_span_run = 0
            else:
                close = _code_span_close(line, code_span_run)
                if close == -1:
                    visible.append(line)
                    continue
                visible.append(line[:close + code_span_run])
                cursor = close + code_span_run
                code_span_run = 0
        while cursor < len(line):
            if in_comment:
                end = line.find("-->", cursor)
                if end == -1:
                    break
                cursor = end + 3
                in_comment = False
                continue
            begin = line.find("<!--", cursor)
            tick = _next_code_opener(line, cursor)
            if tick != -1 and (begin == -1 or tick < begin):
                # A `<!--` inside an inline code span is literal text,
                # including a span that wraps onto a following line:
                # treating it as a comment opener swallowed every
                # heading and link after it. With no closing run ahead
                # in the paragraph, the backtick is literal text and a
                # comment after it is still a comment.
                width = 0
                while tick + width < len(line) and line[tick + width] == "`":
                    width += 1
                close = _code_span_close(line, width, tick + width)
                if close != -1:
                    visible.append(line[cursor:close + width])
                    cursor = close + width
                    continue
                if _span_wraps(lines, index, width):
                    visible.append(line[cursor:])
                    code_span_run = width
                    cursor = len(line)
                    break
                visible.append(line[cursor:tick + width])
                cursor = tick + width
                continue
            if begin == -1:
                visible.append(line[cursor:])
                break
            visible.append(line[cursor:begin])
            visible.append(" ")
            cursor = begin + 4
            in_comment = True
        if in_comment:
            visible.append("\n")
    return "".join(visible)


def markdown_files(root: Path) -> list[Path]:
    # GitHub renders `.MD`/`.markdown` (any case) as Markdown too, so a
    # case-sensitive `*.md` glob lets such a file escape both the docs link
    # check and the no-Markdown-under-ArkLib check.
    # A directory (or FIFO/device) named `*.md` is not a document: it was
    # reported as a missing doc under docs/ and as Markdown under ArkLib/.
    return sorted(
        p for p in root.rglob("*")
        if p.name.lower().endswith((".md", ".markdown"))
        and (p.is_file() or (p.is_symlink() and not p.exists()))
    )


def tracked_markdown_files() -> list[Path]:
    # `docs/kb/_generated/` is machine-generated and refreshed on `main` by the KB
    # generated-files workflow (and is off-limits to feature PRs per the CI guard).
    # Its line-anchored source links are inherently fragile and not hand-maintained,
    # so they are excluded from the link-integrity check.
    docs_md = [p for p in markdown_files(REPO_ROOT / "docs")
               if "_generated" not in p.parts]
    return [
        AGENTS_PATH,
        REPO_ROOT / "README.md",
        REPO_ROOT / "CONTRIBUTING.md",
        REPO_ROOT / "scripts" / "README.md",
        *docs_md,
    ]


def is_git_symlink_checkout() -> bool:
    """Recognize Git's text representation of a tracked symlink."""
    if not CLAUDE_PATH.is_file():
        return False
    try:
        if CLAUDE_PATH.read_bytes() != b"AGENTS.md":
            return False
        config = subprocess.run(
            ["git", "config", "--type=bool", "--get", "core.symlinks"],
            cwd=REPO_ROOT, capture_output=True, check=False,
        )
        if config.returncode != 0 or config.stdout.strip() != b"false":
            return False
        index = subprocess.run(
            ["git", "ls-files", "--stage", "-z", "--", "CLAUDE.md"],
            cwd=REPO_ROOT, capture_output=True, check=False,
        )
    except OSError:
        return False

    records = index.stdout.split(b"\0")
    if index.returncode != 0 or len(records) != 2:
        return False
    metadata, _, filename = records[0].partition(b"\t")
    fields = metadata.split()
    return len(fields) == 3 and fields[0] == b"120000" and fields[2] == b"0" and filename == b"CLAUDE.md"


def check_claude_symlink() -> list[str]:
    errors: list[str] = []
    if not AGENTS_PATH.exists():
        errors.append("Missing AGENTS.md")
        return errors
    if not CLAUDE_PATH.exists() and not CLAUDE_PATH.is_symlink():
        errors.append("Missing CLAUDE.md")
        return errors
    if not CLAUDE_PATH.is_symlink():
        if is_git_symlink_checkout():
            return errors
        errors.append("CLAUDE.md must be a symlink to AGENTS.md")
        return errors

    target = Path(CLAUDE_PATH.readlink())
    if target != Path("AGENTS.md"):
        errors.append(f"CLAUDE.md must point to AGENTS.md, found {target}")
    elif not CLAUDE_PATH.resolve().samefile(AGENTS_PATH):
        errors.append("CLAUDE.md symlink does not resolve to AGENTS.md")
    return errors


def link_destination(raw_target: str) -> str | None:
    """The destination a raw link target names, or None when it is not local.

    Strips an optional title and angle brackets and unescapes ASCII punctuation.
    The result may still carry a `?query` and `#fragment`.
    """
    target = raw_target.strip().strip("`")
    # Split an optional title ("..." / '...' / (...)) from the destination, and
    # unwrap an angle-bracketed destination: CommonMark's way to write a
    # destination holding spaces or parentheses.
    match = re.fullmatch(
        r"""(?:<((?:[^<>\\]|\\.)*)>|(\S+))"""
        r"""(?:\s+(?:"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'"""
        r"""|\((?:[^()\\]|\\.)*\)))?""",
        target,
    )
    if match:
        target = match[1].strip() if match[1] is not None else match[2]
    else:
        target = target.strip("<>").strip()
    # CommonMark removes escapes before URL parsing. Escaped # and ?
    # still delimit a fragment and query, and \%23 still encodes a hash.
    target = re.sub(r"\\([" + re.escape(string.punctuation) + r"])", r"\1", target)
    # Anything with a URI scheme (https:, mailto:, tel:, urn:, ...) or a
    # protocol-relative //host destination is external, not a repository
    # path.  Only "://" and two schemes were recognized before, so a valid
    # [call](tel:+123) or [mirror](//example.com/x.md) was resolved inside
    # the repository and reported as a broken link.  A colon after a slash
    # (docs/a:b.md) is a path, not a scheme, and stays local.
    if (not target or target.startswith("//")
            or re.match(r"[A-Za-z][A-Za-z0-9+.-]*:", target)):
        return None
    return target


def resolve_link(source_file: Path, raw_target: str) -> Path | None:
    target = link_destination(raw_target)
    if target is None:
        return None

    # A query (e.g. GitHub's ?plain=1) and fragment address a view of the
    # linked file; neither is part of its path. Markdown destinations are
    # URL-encoded (e.g. my%20file.md names "my file.md"); decode after
    # splitting so an encoded %3F or %23 stays part of the file name.
    path_part = unquote(target.split("#", 1)[0].split("?", 1)[0].strip())
    if not path_part:
        return None

    if path_part.startswith("/"):
        return (REPO_ROOT / path_part.lstrip("/")).resolve()
    return (source_file.parent / path_part).resolve()


HEADING_RE = re.compile(r"^ {0,3}#{1,6}[ \t]+(.*)$")
SETEXT_RE = re.compile(r"^ {0,3}(=+|-+)[ \t]*$")
# An explicit anchor is an `id` on any element or a `name` on an <a>;
# HTML attribute names are case-insensitive, values may be unquoted, and
# whitespace may surround the `=`. The lookbehind keeps `data-id=` (a
# different attribute) from counting, and the lookahead after `<a` keeps
# `<abbr name=...>` / `<article name=...>` (different elements whose tag
# name merely starts with `a`) from counting as named anchors.
HTML_TAG_WITH_ATTRS_RE = re.compile(
    r"<([A-Za-z][^\s/>]*)((?:[^>\"']|\"[^\"]*\"|'[^']*')*)>")


def html_anchors(text: str) -> set[str]:
    anchors: set[str] = set()
    for tag, attributes in HTML_TAG_WITH_ATTRS_RE.findall(text):
        seen: set[str] = set()
        for match in HTML_ATTRIBUTE_RE.finditer(attributes):
            name = match[1].lower()
            if name in seen:
                continue
            seen.add(name)
            if name != "id" and not (name == "name" and tag.lower() == "a"):
                continue
            value = next((group for group in match.groups()[1:]
                          if group is not None), "")
            if value:
                anchors.add(html.unescape(value))
    return anchors


def heading_slug(text: str) -> str:
    """GitHub's heading-anchor slug: lowercase, punctuation dropped
    (except ``-``/``_``), spaces become hyphens.

    GitHub slugs the *rendered* heading text, so HTML entities are
    decoded first (``Fish &amp; Chips`` anchors as ``fish--chips``, not
    ``fish-amp-chips``), whitespace runs (including tabs) collapse to one
    space, and combining marks survive (``Cafe\u0301`` keeps its accent).
    Entities are decoded after real tags are stripped, so ``&lt;Bar&gt;``
    renders as the text ``<Bar>`` and slugs to ``bar``, not to nothing.
    """
    def rendered(segment: str) -> str:
        segment = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", segment)
        segment = re.sub(r"!?\[([^\]]*)\]\[[^\]]*\]", r"\1", segment)
        return re.sub(r"(?<![A-Za-z0-9_])(_{1,3})(.+?)\1(?![A-Za-z0-9_])",
                      r"\2", segment)

    text = "".join(
        part if index % 2 else rendered(part)
        for index, part in enumerate(re.split(r"(`+[^`]*`+)", text)))
    text = re.sub(r"<[^>]+>", "", text)
    text = html.unescape(text)
    text = re.sub(r"\s+", " ", text.strip().rstrip("#").strip()).lower()
    return "".join(
        "-" if ch == " " else ch
        for ch in text
        if ch in " -_" or ch.isalnum() or unicodedata.category(ch).startswith("M")
    )


def markdown_anchors(path: Path) -> set[str]:
    """Anchors a markdown document exposes: heading slugs (repeated
    headings gain ``-1``, ``-2``, ... suffixes) and explicit HTML anchors.
    Headings inside fences or comments do not count."""
    try:
        text = visible_markdown(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError):
        return set()
    anchors = html_anchors(blank_inline_code(text))
    seen: dict[str, int] = {}
    lines = [quote_body(line) for line in text.splitlines()]

    def paragraph_line(line: str) -> bool:
        # A setext heading is a whole paragraph: not a list item (``- item``
        # before ``---`` is a list and a thematic break), an ATX heading,
        # another underline, a thematic break, or indented code.
        return bool(line.strip()) and not (
            HEADING_RE.match(line) or SETEXT_RE.match(line)
            or re.match(r" {0,3}(?:[-+*]|\d{1,9}[.)])[ \t]", line)
            or re.fullmatch(r" {0,3}(?:(?:\*[ \t]*){3,}|(?:_[ \t]*){3,})", line)
            or line.startswith(("    ", "\t")))

    for i, (depth, line) in enumerate(lines):
        match = HEADING_RE.match(line)
        if match:
            heading = match[1]
        elif SETEXT_RE.match(line) and i > 0:
            # Slug every line of the paragraph above the underline, not
            # just its last line: ``Foo`` / ``bar`` / ``===`` anchors as
            # ``#foo-bar`` on GitHub.
            start = i
            while (start > 0 and lines[start - 1][0] == depth
                   and paragraph_line(lines[start - 1][1])):
                start -= 1
            if start == i:
                continue
            heading = " ".join(text for _, text in lines[start:i])
        else:
            continue
        slug = heading_slug(heading)
        if not slug:
            continue
        # GitHub's slugger suffixes against every anchor already taken,
        # not just repeats of the same heading: Foo / Foo / "Foo 1" /
        # Foo anchor as foo, foo-1, foo-1-1, foo-2. Counting repeats of
        # the base slug alone missed foo-1-1 and reported links to it
        # as broken.
        base = slug
        while slug in seen:
            seen[base] = seen.get(base, 0) + 1
            slug = f"{base}-{seen[base]}"
        seen[slug] = 0
        anchors.add(slug)
    return anchors


def check_markdown_links() -> list[str]:
    errors: list[str] = []
    anchors_cache: dict[Path, set[str]] = {}
    for doc_file in tracked_markdown_files():
        if not doc_file.is_file():
            errors.append(f"Missing documentation file: {doc_file.relative_to(REPO_ROOT)}")
            continue
        try:
            text = doc_file.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            errors.append(
                f"Unreadable documentation file (not UTF-8): "
                f"{doc_file.relative_to(REPO_ROOT).as_posix()}"
            )
            continue
        except OSError as exc:
            # is_file() above does not guarantee readability: a chmod-000
            # file (or one removed mid-run) raised PermissionError /
            # FileNotFoundError here and crashed the whole check with a
            # traceback, so later files were never checked. Report it
            # like the non-UTF-8 case and keep going.
            errors.append(
                f"Unreadable documentation file ({exc.strerror or exc}): "
                f"{doc_file.relative_to(REPO_ROOT).as_posix()}"
            )
            continue
        # Links in comments and fenced examples are not active Markdown links.
        text = visible_markdown(text)
        # Blank inline code in place: deleting it would pull later text to the
        # start of its line, where a bracketed aside could look like a
        # reference-style link definition, and would empty link text such as
        # [`code`](target.md) so the link went unchecked.
        text = blank_inline_code(text)
        # CommonMark: the first definition of a label wins (labels match
        # case-insensitively with whitespace collapsed); later duplicates
        # are inert text, so checking them reports destinations no reader
        # can reach. Definitions inside blockquotes/list items do count.
        seen_labels: set[str] = set()
        reference_targets: list[str] = []
        for label, destination in REFERENCE_LINK_RE.findall(text):
            key = " ".join(label.split()).casefold()
            if key and key not in seen_labels:
                seen_labels.add(key)
                reference_targets.append(destination)
        targets = link_targets(text) + reference_targets \
            + html_link_targets(text)
        for raw_target in targets:
            target = link_destination(raw_target)
            if target is None:
                continue
            path_part, _, fragment = target.partition("#")
            fragment = unquote(fragment.strip())
            path_part, has_query, _ = path_part.partition("?")
            if has_query:
                # A query selects a view of the file (e.g. GitHub's ?plain=1,
                # whose #L12 fragments name lines), not its rendered headings.
                fragment = ""
            if path_part.strip():
                resolved = resolve_link(doc_file, raw_target)
                if resolved is None:
                    continue
            elif fragment:
                # A bare `#anchor` link targets this document itself.
                resolved = doc_file.resolve()
            else:
                continue
            # A link resolving outside the repository is broken for every
            # reader of the repository, even when the escaping path exists
            # on the machine running this check.
            if not resolved.is_relative_to(REPO_ROOT.resolve()) or not resolved.exists():
                rel_doc = doc_file.relative_to(REPO_ROOT).as_posix()
                errors.append(f"Broken link in {rel_doc}: {raw_target}")
                continue
            if fragment and resolved.suffix.lower() in (".md", ".markdown") \
                    and not resolved.is_file():
                # A directory named `*.md` exposes no headings; the
                # fragment check below only ran for regular files, so
                # `docs/foo.md#anchor` passed unchecked.
                rel_doc = doc_file.relative_to(REPO_ROOT).as_posix()
                errors.append(f"Broken anchor in {rel_doc}: {raw_target}")
            elif fragment and resolved.is_file() \
                    and resolved.suffix.lower() in (".md", ".markdown"):
                if resolved not in anchors_cache:
                    anchors_cache[resolved] = markdown_anchors(resolved)
                if fragment not in anchors_cache[resolved]:
                    rel_doc = doc_file.relative_to(REPO_ROOT).as_posix()
                    try:
                        rel_target = resolved.relative_to(REPO_ROOT).as_posix()
                    except ValueError:
                        rel_target = str(resolved)
                    errors.append(
                        f"Broken anchor in {rel_doc}: {raw_target} "
                        f"(no heading `#{fragment}` in {rel_target})")
    return errors


def check_docbuild_toolchain() -> list[str]:
    """`docbuild/` inherits the root toolchain, but its doc-gen4 tag is pinned by hand. `lake update`
    writes the newest toolchain among the docbuild package's dependencies, so a mismatched tag would
    build the docs, and the shared ArkLib build, under a different Lean."""
    try:
        toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    except (OSError, UnicodeError) as exc:
        return [f"Cannot read lean-toolchain: {exc}"]
    revision = toolchain.split(":", 1)[-1]
    lakefile = REPO_ROOT / "docbuild" / "lakefile.toml"
    try:
        requires = tomllib.loads(lakefile.read_text(encoding="utf-8")).get("require", [])
    except (OSError, UnicodeError, tomllib.TOMLDecodeError) as exc:
        return [f"Cannot read docbuild/lakefile.toml: {exc}"]
    if not isinstance(requires, list) or not all(isinstance(r, dict) for r in requires):
        return ["Expected [[require]] tables in docbuild/lakefile.toml"]
    tags = [r.get("rev") for r in requires if r.get("name") in ("doc-gen4", "«doc-gen4»")]
    if not revision or tags != [revision]:
        return [f"docbuild/lakefile.toml pins doc-gen4 at {tags}, but lean-toolchain is {toolchain}"]
    return []


def check_lean_tree_markdown() -> list[str]:
    return [f"Markdown belongs outside ArkLib: {p.relative_to(REPO_ROOT).as_posix()}"
            for p in markdown_files(REPO_ROOT / "ArkLib")]


def main(argv: list[str] | None = None) -> int:
    if argv:
        print("usage: check-docs-integrity.py (no arguments)", file=sys.stderr)
        return 2
    all_errors: list[str] = []

    print("Checking CLAUDE.md symlink...")
    all_errors.extend(check_claude_symlink())

    print("Checking the Lean-tree documentation boundary...")
    all_errors.extend(check_lean_tree_markdown())

    print("Checking tracked markdown links...")
    all_errors.extend(check_markdown_links())
    all_errors.extend(check_docbuild_toolchain())

    if all_errors:
        print(f"\n{len(all_errors)} issue(s) found:\n")
        for err in all_errors:
            print(f"  - {err}")
        return 1

    print("\nAll documentation integrity checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
