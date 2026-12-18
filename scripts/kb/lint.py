#!/usr/bin/env python3
"""Lint the ArkLib knowledge base for basic structural consistency."""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path, PureWindowsPath
from urllib.parse import urlsplit, urlunsplit

from common import (
    DEFAULT_BIB_PATH,
    DEFAULT_CITATIONS_JSON,
    DEFAULT_LEAN_ROOT,
    DEFAULT_REFERENCES_JSON,
    REPO_ROOT,
    load_bib_entries,
)
from extract_lean_citations import extract_citations


PAPERS_DIR = REPO_ROOT / "docs" / "kb" / "papers"
SOURCES_DIR = REPO_ROOT / "docs" / "kb" / "sources"


def paper_page_paths() -> list[Path]:
    """Paper pages in the KB tree, whatever case the .md extension uses.

    A page saved as ``Key.MD`` renders like any other paper page, so
    globbing only ``*.md`` left it entirely unlinted: no bibkey check, no
    required-heading check, and its key never counted as having a page.
    """

    if not PAPERS_DIR.is_dir():
        return []
    return sorted(
        path
        for path in PAPERS_DIR.iterdir()
        if path.is_file() and path.suffix.lower() == ".md"
    )

REQUIRED_PAPER_HEADINGS = [
    "## At A Glance",
    "## What ArkLib Uses From This Paper",
    "## Main ArkLib Touchpoints",
    "## Source Access",
]


def load_reference_keys(references_json: Path, bib_path: Path) -> set[str]:
    """Load the known bibliography keys."""

    if references_json.exists():
        if not references_json.is_file():
            # A FIFO/device squatting on the generated path would block
            # read_text forever; refuse like a malformed export instead
            # of hanging (or silently falling back to the .bib).
            raise ValueError(
                f"{references_json} is not a regular file; "
                "regenerate it with sync_from_bib.py")
        payload = json.loads(references_json.read_text(encoding="utf-8"))
        entries = payload.get("entries") if isinstance(payload, dict) else None
        if not isinstance(entries, dict):
            raise ValueError(
                f"{references_json} is missing an `entries` object; "
                "regenerate it with sync_from_bib.py")
        return set(entries)
    return {entry.key for entry in load_bib_entries(bib_path)}


def load_reference_keys_from_bib(bib_path: Path) -> set[str]:
    """Load the bibliography keys directly from the source BibTeX file."""

    return {entry.key for entry in load_bib_entries(bib_path)}


def load_cited_keys(citations_json: Path) -> set[str]:
    """Load the cited keys from the generated citation map if present."""

    if not citations_json.exists():
        return set()
    if not citations_json.is_file():
        # As above: a FIFO would hang read_text, and treating it as
        # absent would report every cited key as uncited.
        raise ValueError(
            f"{citations_json} is not a regular file; "
            "regenerate it with extract_lean_citations.py")
    payload = json.loads(citations_json.read_text(encoding="utf-8"))
    keys = payload.get("keys") if isinstance(payload, dict) else None
    if not isinstance(keys, dict):
        raise ValueError(
            f"{citations_json} is missing a `keys` object; "
            "regenerate it with extract_lean_citations.py")
    return set(keys)


def extract_cited_keys(lean_root: Path, reference_keys: set[str]) -> set[str]:
    """Extract cited keys directly from Lean sources."""

    payload = extract_citations(lean_root, sorted(reference_keys))
    return set(payload.get("keys", {}))


def strip_yaml_comment(value: str) -> str:
    """Drop a trailing YAML comment from a scalar value.

    A comment starts at a ``#`` preceded by whitespace (or at the start of
    the value); a ``#`` glued to a plain scalar, as in a URL fragment, is
    part of the value. Inside a quoted scalar, ``#`` is literal text and
    only a comment after the closing quote is dropped.
    """

    value = value.strip()
    if value.startswith("#"):
        return ""
    if value[:1] in ("'", '"'):
        quote = value[0]
        index = 1
        while index < len(value):
            char = value[index]
            if quote == '"' and char == "\\":
                index += 2
                continue
            if char == quote:
                if quote == "'" and value[index + 1 : index + 2] == "'":
                    index += 2
                    continue
                rest = value[index + 1 :].strip()
                if not rest or rest.startswith("#"):
                    return value[: index + 1]
                return value
            index += 1
        return value
    for index in range(1, len(value)):
        if value[index] == "#" and value[index - 1] in " \t":
            return value[:index].rstrip()
    return value


def _split_yaml_field(line: str) -> tuple[str, str] | None:
    """Split a top-level ``key: value`` line, honouring a quoted key.

    YAML allows ``"bibkey": K`` and ``'bibkey': K``; the quoted spelling
    names the same field as the plain one, so storing the key with its
    quotes made lint report the bibkey missing/mismatched. A quoted key
    may also contain ``": "`` itself, so the separator colon is the one
    after the closing quote, not the first colon on the line.
    """

    if line[:1] in ("'", '"'):
        quote = line[0]
        index = 1
        while index < len(line):
            char = line[index]
            if quote == '"' and char == "\\":
                index += 2
                continue
            if char == quote:
                if quote == "'" and line[index + 1 : index + 2] == "'":
                    index += 2
                    continue
                rest = line[index + 1 :].lstrip()
                if not rest.startswith(":"):
                    return None
                return _unquote_yaml_scalar(line[: index + 1]), rest[1:]
            index += 1
        return None
    if ":" not in line:
        return None
    key, value = line.split(":", 1)
    return _unquote_yaml_scalar(key.strip()), value



def _quote_close_index(text: str, quote: str, start: int) -> int:
    """Index of the quote closing a YAML quoted scalar, or -1."""
    index = start
    while index < len(text):
        char = text[index]
        if quote == '"' and char == "\\":
            index += 2
            continue
        if char == quote:
            if quote == "'" and text[index + 1 : index + 2] == "'":
                index += 2
                continue
            return index
        index += 1
    return -1


def _open_quote(value: str) -> str | None:
    """The quote opening a YAML scalar that does not close on this line."""
    stripped = value.strip()
    if stripped[:1] in ("'", '"') and _quote_close_index(
        stripped, stripped[0], 1
    ) == -1:
        return stripped[0]
    return None


_BLOCK_HEADER = re.compile(
    r"\s*([|>])([+-]?[1-9]?|[1-9][+-])(?:[ \t]+#.*)?\s*"
)


def _block_scalar(
    lines: list[str], index: int, style: str, indicators: str
) -> tuple[str, int]:
    """Read an indented top-level literal or folded scalar and its end index."""
    indent = next((int(c) for c in indicators if c.isdigit()), None)
    content: list[str] = []
    while index < len(lines):
        line = lines[index]
        if line.strip():
            spaces = len(line) - len(line.lstrip(" "))
            if indent is None:
                if not spaces:
                    break
                indent = spaces
            if spaces < indent:
                break
            content.append(line[indent:])
        else:
            content.append("")
        index += 1

    # Fold adjacent text lines, retaining breaks around more-indented
    # material and one break for each blank line between paragraphs.
    pieces: list[str] = []
    previous = ""
    blanks = 0
    for line in content:
        if not line:
            blanks += 1
            continue
        if not previous:
            pieces.append("\n" * blanks)
        elif style == "|" or previous[0].isspace() or line[0].isspace():
            pieces.append("\n" * (blanks + 1))
        else:
            pieces.append("\n" * blanks if blanks else " ")
        pieces.append(line)
        previous = line
        blanks = 0
    if "+" in indicators:
        pieces.append("\n" * (blanks + bool(previous)))
    elif "-" not in indicators and previous:
        pieces.append("\n")
    return "".join(pieces), index


def _joined_yaml_fields(lines: list[str]) -> list[tuple[str, str]]:
    """Top-level ``key: value`` fields, joining multi-line quoted scalars.

    A quoted scalar may span lines; its continuation lines are scalar
    content, not fields of their own, however field-shaped they look.
    """
    fields: list[tuple[str, str]] = []
    index = 0
    while index < len(lines):
        line = lines[index]
        index += 1
        # Only a top-level `key: value` line is a field: a tab-indented
        # line is nested (and tab indentation is invalid YAML), and a
        # `- `/`#` line is a list item or comment. Counting a nested
        # tab-indented `bibkey:` as the page bibkey lets a page with no
        # top-level bibkey pass the mismatch check.
        if not line or line[0] in " \t-#" or ":" not in line:
            continue
        split = _split_yaml_field(line)
        if split is None:
            continue
        key, value = split
        block = _BLOCK_HEADER.fullmatch(value)
        if block:
            text, index = _block_scalar(lines, index, *block.groups())
            # Protect literal # signs, quotes and line breaks from the
            # scalar comment and escape parser used by both consumers.
            fields.append((key, json.dumps(text, ensure_ascii=False)))
            continue
        quote = _open_quote(value)
        while quote is not None and index < len(lines):
            continuation = lines[index]
            index += 1
            value += "\n" + continuation
            if _quote_close_index(continuation, quote, 0) != -1:
                quote = None
        fields.append((key, value))
    return fields


def _frontmatter_span(text: str) -> tuple[int, int, int] | None:
    """(block start, block end, body start) of the frontmatter, or None.

    The closing delimiter is the first ``---`` line that is not inside
    a multi-line quoted scalar: a ``---`` line inside one is scalar
    content, and closing there dropped every field after the scalar.
    ``text`` must already be newline/BOM-normalized.
    """
    opening = re.match(r"---[ \t]*\n", text)
    if not opening:
        return None
    pos = opening.end()
    quote: str | None = None
    while pos <= len(text):
        line_end = text.find("\n", pos)
        if line_end == -1:
            line_end = len(text)
        line = text[pos:line_end]
        if quote is None and re.fullmatch(r"---[ \t]*", line):
            body_start = line_end + 1 if line_end < len(text) else line_end
            return opening.end(), pos, body_start
        if quote is not None:
            if _quote_close_index(line, quote, 0) != -1:
                quote = None
        elif line and line[0] not in " \t-#" and ":" in line:
            split = _split_yaml_field(line)
            if split is not None:
                quote = _open_quote(split[1])
        if line_end == len(text):
            break
        pos = line_end + 1
    return None

def parse_frontmatter(
    text: str, errors: list[str] | None = None, where: str = "frontmatter"
) -> dict[str, str]:
    """Parse the top-level YAML frontmatter block with a minimal line-based parser.

    A repeated key is invalid frontmatter: the last value wins in the
    returned mapping, but each repeat is appended to ``errors`` (when given)
    so lint can report it instead of silently keeping only one value.
    """

    # A paper page saved with CRLF (or CR) endings has the same frontmatter;
    # without this the delimiters never match and every field reads missing.
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    # A UTF-8 BOM (common from Windows editors) is not part of the
    # delimiter, and the closing delimiter may be the last line of the
    # file with no trailing newline or body after it; both are the same
    # frontmatter, not a page with every field missing.
    text = text.removeprefix("\ufeff")
    # A delimiter may carry trailing spaces/tabs (`--- `, as editors and
    # YAML itself allow); requiring exactly `---\n` read such a page as
    # having no frontmatter at all, so every field reported missing.
    span = _frontmatter_span(text)
    if span is None:
        return {}
    block = text[span[0]:span[1]]
    fields: dict[str, str] = {}
    for key, value in _joined_yaml_fields(block.splitlines()):
        if key in fields and errors is not None:
            errors.append(f"Duplicate frontmatter key {key!r} in {where}")
        fields[key] = _unquote_yaml_scalar(strip_yaml_comment(value))
    return fields


def is_quoted_yaml_scalar(value: str) -> bool:
    """Return true if ``value`` is explicitly quoted as a YAML string."""

    return len(value) >= 2 and (
        (value.startswith('"') and value.endswith('"')) or (value.startswith("'") and value.endswith("'"))
    )


def _unquote_yaml_scalar(value: str) -> str:
    """Strip YAML quoting so quoted and plain spellings compare equal.

    Frontmatter already quotes some fields (``title: "..."``), so a quoted
    ``bibkey`` or ``canonical_url`` is the same value as the plain spelling,
    not a mismatch or a distinct URL.
    """

    if not is_quoted_yaml_scalar(value):
        return value
    inner = value[1:-1]
    if "\n" in inner:
        # An escaped break suppresses the separator in a double-quoted
        # scalar. An escaped backslash immediately before it stays literal.
        if value.startswith('"'):
            inner = re.sub(r"(?<!\\)((?:\\\\)*)\\\n[ \t]*", r"\1", inner)

        def fold_breaks(match: re.Match[str]) -> str:
            count = match[0].count("\n")
            return " " if count == 1 else "\n" * (count - 1)

        inner = re.sub(r"[ \t]*(?:\n[ \t]*)+", fold_breaks, inner)
    if value.startswith("'"):
        return inner.replace("''", "'")
    # YAML double-quoted scalars carry backslash escapes (\n, \/, \uXXXX,
    # ...); scaffold_paper.yaml_quote is json.dumps, so a non-ASCII title
    # is written with \uXXXX and must read back as the character, not the
    # six literal characters. An unknown escape is invalid YAML; keep it
    # literal rather than inventing a value.
    simple = {
        "0": "\0", "a": "\a", "b": "\b", "t": "\t", "\t": "\t",
        "n": "\n", "v": "\v", "f": "\f", "r": "\r", "e": "\x1b",
        " ": " ", '"': '"', "/": "/", "\\": "\\",
        "N": "\u0085", "_": "\u00a0", "L": "\u2028", "P": "\u2029",
    }
    hex_widths = {"x": 2, "u": 4, "U": 8}
    out: list[str] = []
    index = 0
    while index < len(inner):
        if inner[index] == "\\" and index + 1 < len(inner):
            esc = inner[index + 1]
            if esc in simple:
                out.append(simple[esc])
                index += 2
                continue
            width = hex_widths.get(esc, 0)
            digits = inner[index + 2 : index + 2 + width]
            if width and len(digits) == width:
                try:
                    out.append(chr(int(digits, 16)))
                    index += 2 + width
                    continue
                except (ValueError, OverflowError):
                    pass
        out.append(inner[index])
        index += 1
    return "".join(out)


def _heading_plain_text(value: str) -> str:
    value = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", value)
    value = re.sub(r"\[([^\]]*)\]\[[^\]]*\]", r"\1", value)
    value = re.sub(r"`+([^`]*)`+", r"\1", value)
    value = re.sub(r"<[^>]+>", "", value)
    for pattern in (r"\*\*([^*]+)\*\*", r"__([^_]+)__", r"~~([^~]+)~~",
                    r"\*([^*]+)\*", r"(?<!\w)_([^_]+)_(?!\w)"):
        value = re.sub(pattern, r"\1", value)
    return " ".join(value.split())


def has_required_heading(text: str, heading: str) -> bool:
    """True only for a line that is the heading itself.

    A substring search also accepts "## At A GlanceXYZ" and a prose mention
    of the heading, neither of which is the required section. A Markdown
    ATX closing sequence ("## At A Glance ##") still counts, as do the
    rendered forms of the same heading: inline emphasis, a link or code
    span around its words, and a Setext underline at the same level.
    """

    hashes, _, title = heading.partition(" ")
    target = _heading_plain_text(title)
    lines = text.splitlines()
    for index, line in enumerate(lines):
        # Four or more columns of indent make an indented code block in
        # CommonMark, not a heading, however the stripped text reads. A
        # tab advances to the next multiple of four columns, so
        # " \t## ..." (one space, then a tab to column 4) is code too,
        # not only a leading tab or four spaces.
        indent = line[: len(line) - len(line.lstrip(" \t"))]
        if len(indent.expandtabs(4)) >= 4:
            continue
        stripped = line.strip()
        atx = re.fullmatch(r"(#{1,6})[ \t]+(.+)", stripped)
        if atx and len(atx.group(1)) == len(hashes):
            content = re.sub(r"[ \t]+#+$", "", atx.group(2).strip())
            if _heading_plain_text(content) == target:
                return True
        if _heading_plain_text(stripped) != target:
            continue
        if index and lines[index - 1].strip() and not re.fullmatch(
                r"#{1,6}[ \t]+.+", lines[index - 1].strip()):
            continue
        if index + 1 >= len(lines):
            continue
        underline = lines[index + 1]
        indent = underline[: len(underline) - len(underline.lstrip(" \t"))]
        if len(indent.expandtabs(4)) >= 4:
            continue
        marker = "=" if len(hashes) == 1 else "-"
        if len(hashes) <= 2 and re.fullmatch(
                re.escape(marker) + r"+", underline.strip()):
            return True
    return False


def _is_flow_prefix_token(token: str) -> bool:
    """Whether *token* is a well-formed anchor/tag before a flow value.

    A bare ``&`` (anchor without a name) and an unclosed verbatim tag
    (``!<x``) start with the right character but are not valid YAML
    prefixes, so checking only the first character let ``[& [1]]`` and
    ``[!<x [1]]`` lint clean.  ``!`` alone (the non-specific tag), a
    closed ``!<...>``, local/handle tags with a suffix, and ``&name``
    anchors stay valid.
    """
    if token.startswith("&"):
        return len(token) > 1 and not any(c in ",[]{}" for c in token[1:])
    if token == "!":
        return True
    if token.startswith("!<"):
        return token.endswith(">") and len(token) > 3
    if token.startswith("!"):
        # Local tag (!foo) or handle tag (!!str, !h!suffix); a handle
        # with no suffix (!!, !h!) is not a complete tag property.
        return re.fullmatch(r"!(?:!|[A-Za-z0-9_-]+!)?[^\s,\[\]{}!][^\s,\[\]{}!]*", token) is not None
    return False


class _FlowCollection:
    """Track delimiters, quotes and mapping colons across YAML flow lines.

    A comma begins another item, so two items need one between them
    (`[{a: 1} {b: 2}]` and `["a" "b"]` are not two items) and an entry
    may not be empty (`[a,, b]`), though a trailing comma may. A segment
    may contain one mapping colon (`{title: Foo}`), but not two
    (`{title: Foo: Bar}`), and a flow mapping may not repeat a key
    (`{title: Foo, title: Bar}`), matching the duplicate-key error
    block frontmatter already gets. Consume the original
    text so a # inside a quoted item cannot hide the closing bracket or
    the rest of the mapping.
    """

    def __init__(self, first_line: int) -> None:
        self.first_line = first_line
        self.stack: list[str] = []
        self.quote: str | None = None
        self.segment = ""
        self.mapping_colon = False
        # A closed nested collection or quoted scalar is a complete
        # value: only a comma, a closer, or a mapping colon may follow.
        self.after_value = False
        # No item has started since the last opener or comma, so a
        # comma here would leave an empty entry.
        self.item_start = True
        # Scalar keys seen per open collection, parallel to ``stack``;
        # only ``{`` frames collect, so ``[a: 1, a: 2]`` (a sequence of
        # one-pair mappings) and nested mappings stay independent.
        self.keys: list[set[str]] = []
        self.quoted_key: str | None = None
        self.quote_text = ""

    def _flow_key(self) -> str | None:
        """Normalized scalar key in the current segment, or None.

        A closed nested collection as key (``{[a]: 1}``) leaves no
        scalar text to compare, so it is skipped rather than read as
        the empty (null) key ``{ : 1}`` spells. Quoted and plain
        spellings of one key (``{"a": 1, a: 2}``) normalize alike, as
        do explicit-key, anchor, and tag prefixes (``{? a: 1}``).
        """
        segment = self.segment.strip()
        if self.quoted_key is not None and segment.endswith(("'", '"')):
            return self.quoted_key
        # Remove properties without folding spaces inside a plain key.
        while segment and (segment[0] in "&!" or segment == "?" or
                           (segment.startswith("?") and segment[1].isspace())):
            parts = segment.split(None, 1)
            segment = parts[1] if len(parts) > 1 else ""
        if not segment and self.after_value:
            return None
        return segment

    def _record_key(self) -> str | None:
        """Record the segment as a key of the innermost ``{``, if any."""
        if not self.stack or self.stack[-1] != "{":
            return None
        key = self._flow_key()
        if key is None:
            return None
        if key in self.keys[-1]:
            return f"Duplicate YAML flow mapping key {key!r}"
        self.keys[-1].add(key)
        return None

    def scan(self, text: str) -> str | None:
        """Read one line and return the first lint error, if any."""
        malformed = "Malformed YAML flow collection"
        if self.quote is not None:
            # Preserve the physical break until scalar decoding, including
            # escaped breaks which contribute no space.
            self.quote_text += "\n"
        if self.quote is None and text.strip() in ("---", "..."):
            return malformed
        index = 0
        while index < len(text):
            char = text[index]
            following = text[index + 1 : index + 2]
            if self.quote is not None:
                if self.quote == '"' and char == "\\":
                    self.quote_text += char + following
                    index += 2
                    continue
                if char == self.quote:
                    if char == "'" and following == "'":
                        self.quote_text += "''"
                        index += 2
                        continue
                    self.quoted_key = _unquote_yaml_scalar(char + self.quote_text + char)
                    self.quote = None
                    self.after_value = True
                    self.item_start = False
                else:
                    self.quote_text += char
                index += 1
                continue
            if char == "#" and (index == 0 or text[index - 1] in " \t[{,"):
                break
            if self.after_value and char not in " \t,]}:":
                return malformed
            if (
                char in ("@", "`")
                and (not self.segment or self.segment[-1].isspace())
                and all(token == "?" or _is_flow_prefix_token(token)
                        for token in self.segment.split())
            ):
                return f"Unquoted YAML scalar starts with reserved indicator {char!r}"
            if char in "'\"":
                prefix = self.segment.split()
                # A broken property before a quoted item must fail just
                # as it would before a nested collection. A quote inside
                # a plain scalar, as in It's, remains ordinary text.
                for token in prefix:
                    if token == "?":
                        continue
                    if token[:1] not in "&!":
                        break
                    if not _is_flow_prefix_token(token):
                        return malformed
                else:
                    self.quote = char
                    self.quote_text = ""
                    self.quoted_key = None
                    self.segment += char
                    self.item_start = False
                    index += 1
                    continue
            if char in "[{,]}":
                if char in "[{" and any(
                    token != "?" and not _is_flow_prefix_token(token)
                    for token in self.segment.split()
                ):
                    # A plain scalar cannot run into a collection
                    # (`[a [b]]`); anchors, tags, and an explicit-key
                    # marker may precede one.
                    return malformed
                if char == "," and self.item_start:
                    return malformed
                if char in ",]}" and not self.mapping_colon and not self.item_start:
                    # A key with no value (`{a, a}`) ends at the comma
                    # or closer; after a colon the segment is a value.
                    duplicate = self._record_key()
                    if duplicate:
                        return duplicate
                self.segment = ""
                self.mapping_colon = False
                self.quoted_key = None
                if char in "[{":
                    self.stack.append(char)
                    self.keys.append(set())
                    self.item_start = True
                elif char == ",":
                    self.after_value = False
                    self.item_start = True
                elif char in "]}":
                    if not self.stack or self.stack.pop() != ("[" if char == "]" else "{"):
                        return malformed
                    self.keys.pop()
                    if not self.stack:
                        rest = text[index + 1 :].strip()
                        return malformed if rest and not rest.startswith("#") else None
                    self.after_value = True
                    self.item_start = False
            elif char == ":" and (
                following in (" ", "\t", "", ",", "}", "]", "{", "[")
                or self.segment.strip() in ('"', "'")
            ):
                # JSON-style quoted keys also allow an adjacent value
                # (`{"title":"x"}`). URLs, times and Foo:Bar are plain text.
                if self.mapping_colon:
                    return "Unquoted YAML scalar with ': ' or trailing ':'"
                duplicate = self._record_key()
                if duplicate:
                    return duplicate
                self.mapping_colon = True
                self.segment = ""
                self.quoted_key = None
                self.after_value = False
                self.item_start = False
            else:
                self.segment += char
                if char not in " \t":
                    self.item_start = False
                    if char == ":":
                        # A colon after a closed key whose value is
                        # glued to it (`{[a]:1}`) is still a mapping
                        # colon, not a missing comma.
                        self.after_value = False
            index += 1
        return None


def _yaml_tab_outside_quotes(
    line: str,
    quote: str | None,
    flow: _FlowCollection | None,
    plain: bool,
) -> bool:
    """Find tabs that PyYAML rejects as token separators.

    A quote can start a scalar after a key, item marker or property, but
    never partway through a plain scalar, even after a space. A comment
    can start after a complete token or a space, not in a URL fragment.
    """
    in_flow = flow is not None
    if flow is not None:
        # A plain item may continue on a new line. A property on its
        # own still permits a quoted item on the following line.
        plain = not flow.after_value and any(
            token != "?" and not _is_flow_prefix_token(token)
            for token in flow.segment.split()
        )
    index = 0
    while index < len(line):
        if quote is not None:
            closing = _quote_close_index(line, quote, index)
            if closing == -1:
                return False
            index = closing + 1
            quote = None
            plain = False
            continue
        char = line[index]
        following = line[index + 1 : index + 2]
        if char == "\t":
            return True
        if char == "#" and (not plain or index == 0 or line[index - 1] == " "):
            return False
        if in_flow and char in "[],{}":
            plain = False
        elif char == ":" and (following == " " or (in_flow and not plain)):
            plain = False
        elif not plain and char != " ":
            if char in "\"'":
                quote = char
            elif char in "[{":
                in_flow = True
            elif char in "&!":
                # Skip the tag or anchor, stopping before any separator.
                while index + 1 < len(line) and not line[index + 1].isspace():
                    index += 1
            elif char not in "-?" or following != " ":
                plain = True
        index += 1
    return False


def _block_content_indent(
    lines: list[str], index: int, parent: int, indicators: str
) -> int:
    """Find the first column where a tab is literal block-scalar content."""
    for char in indicators:
        if char.isdigit():
            return parent + int(char)
    # Without an explicit width, the first nonempty line fixes the indent.
    # Only spaces count here, since a tab can itself start the content.
    minimum = parent + 1
    while index < len(lines):
        line = lines[index]
        text = line.lstrip(" ")
        minimum = max(minimum, len(line) - len(text))
        if text:
            break
        index += 1
    return minimum


def lint_plain_yaml_scalars(path: Path, lines: list[str]) -> list[str]:
    """Catch plain scalar values that are likely invalid YAML."""

    errors: list[str] = []
    quote: str | None = None
    block_indent: int | None = None
    pending_indent: int | None = None
    plain_indent: int | None = None
    flow: _FlowCollection | None = None
    tab_error: str | None = None

    def scan_flow(text: str, number: int) -> None:
        nonlocal flow
        if flow is None:
            flow = _FlowCollection(number)
        error = flow.scan(text)
        # A tab after a second mapping colon triggers both checks. Keep
        # scanning to update the nesting state, but report the line once.
        if error and not tab_error:
            errors.append(f"{error} in {path.relative_to(REPO_ROOT)}:{number}")
        if error or not flow.stack:
            flow = None

    def reserved_error(scalar: str, number: int) -> bool:
        # ``@`` and backtick are YAML reserved indicators: a plain
        # scalar may not start with either (``title: @foo`` is a scanner
        # error, not the string "@foo"), though both are ordinary text
        # later in a scalar (``a@b``) or inside quotes.
        if scalar[:1] not in ("@", "`"):
            return False
        rel_path = path.relative_to(REPO_ROOT)
        errors.append(
            f"Unquoted YAML scalar starts with reserved indicator "
            f"{scalar[0]!r} in {rel_path}:{number}"
        )
        return True

    for line_number, line in enumerate(lines, 1):
        text = line.lstrip(" ")
        indent = len(line) - len(text)
        if block_indent is not None:
            if not text or indent >= block_indent:
                continue
            block_indent = None
        tab_error = None
        if "\t" in line:
            active_quote = flow.quote if flow is not None else quote
            plain = plain_indent is not None and indent > plain_indent
            if text.startswith("\t") and active_quote is None:
                tab_error = "Tab indentation"
            elif _yaml_tab_outside_quotes(line, active_quote, flow, plain):
                tab_error = "Tab character"
            if tab_error:
                rel_path = path.relative_to(REPO_ROOT)
                errors.append(f"{tab_error} in YAML in {rel_path}:{line_number}")
        if quote is not None:
            # Continuation of a multi-line quoted scalar: scalar
            # content, not a plain scalar field, however it reads.
            if _quote_close_index(line, quote, 0) != -1:
                quote = None
            continue
        if flow is not None:
            scan_flow(line, line_number)
            continue
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            # A YAML comment line is not a field, however many colons its
            # prose carries ("# note: see: this"). Blank/comment lines do
            # not end a plain scalar either: an indented continuation may
            # still follow them.
            continue
        # A block header on its own line is relative to its key or dash.
        parent_indent, pending_indent = pending_indent, None
        if stripped == "---":
            plain_indent = None
            continue
        if plain_indent is not None:
            if indent > plain_indent:
                # A line indented past a plain scalar's key folds into
                # that scalar, so a field-shaped continuation
                # ("title: Foo" then "  bar: baz") is the same
                # "mapping values are not allowed here" error as the
                # one-line spelling, not a nested field. A sibling key
                # at the key's own indent (including one aligned under
                # a sequence item's first key) ends the scalar instead.
                continuation = strip_yaml_comment(stripped)
                if not tab_error and (": " in continuation or continuation.endswith(":")):
                    rel_path = path.relative_to(REPO_ROOT)
                    errors.append(
                        f"Unquoted YAML scalar with ': ' or trailing ':' "
                        f"in {rel_path}:{line_number}"
                    )
                continue
            plain_indent = None
        # A nested mapping field or a sequence item's mapping field is
        # still a plain scalar field: `  title: Foo: Bar` and
        # `- name: Foo: Bar` are the same invalid YAML as the top-level
        # spelling, so strip sequence markers instead of skipping every
        # indented or dash-led line (which also hid block-scalar state).
        content = stripped
        item_indent = indent
        while content == "-" or content.startswith(("- ", "-\t")):
            item_indent = indent + len(stripped) - len(content)
            content = content[1:].lstrip(" \t")
        if not content or content.startswith("#"):
            pending_indent = item_indent
            continue
        # A sequence item may itself be an anchored or tagged collection.
        flow_text = re.sub(r"^(?:[&!]\S+(?:\s+|$))+", "", content)
        if flow_text.startswith(("[", "{")):
            scan_flow(flow_text, line_number)
            continue
        quote = _open_quote(flow_text)
        if quote is not None:
            # A quoted list item may wrap across several lines, just
            # like a quoted field value.
            continue
        if block := _BLOCK_HEADER.fullmatch(flow_text):
            if content == stripped and parent_indent is not None:
                item_indent = parent_indent
            block_indent = _block_content_indent(lines, line_number, item_indent, block[2])
            continue
        # Split like the frontmatter parser: a quoted key may itself
        # contain ': ' (`"a: b": "c: d"`), and splitting on the first
        # colon read the value as `b": "c: d` and flagged a quoted field.
        split = _split_yaml_field(content)
        if split is None:
            # Plain sequence items and values starting on their own
            # line can also fold over subsequent lines. Only their first
            # token can start with a reserved indicator.
            scalar = re.sub(r"^\?\s+", "", flow_text)
            scalar = re.sub(r"^(?:[&!]\S+\s+)+", "", scalar)
            scalar = strip_yaml_comment(scalar).strip()
            if scalar and not is_quoted_yaml_scalar(scalar):
                reserved_error(scalar, line_number)
                plain_indent = indent if content != stripped else max(0, indent - 1)
            continue
        key, value = split
        # A quoted key is unquoted by the split, so only a plain key
        # (after any explicit-key marker or anchor/tag) can start with
        # a reserved indicator. Report it without skipping the value
        # handling below, which owns block-scalar and quote state.
        if content[:1] not in ("'", '"'):
            plain_key = re.sub(r"^\?\s+", "", key.strip())
            plain_key = re.sub(r"^(?:[&!]\S+\s+)+", "", plain_key)
            reserved_error(plain_key, line_number)
        # Anchors and tags may precede either a scalar or a nested
        # mapping. On their own they do not start a plain scalar.
        value = re.sub(r"^(?:[&!]\S+(?:\s+|$))+", "", value.strip())
        key_indent = indent + len(stripped) - len(content)
        if block := _BLOCK_HEADER.fullmatch(value):
            # Content must out-indent the key itself, which for a
            # sequence item (`- notes: |`) sits past the dash, so a
            # sibling key aligned under it ends the block.
            block_indent = _block_content_indent(lines, line_number, key_indent, block[2])
            continue
        quote = _open_quote(value)
        if quote is not None:
            continue
        if value.startswith(("[", "{")):
            scan_flow(value, line_number)
            continue
        value = strip_yaml_comment(value)
        if not value:
            pending_indent = key_indent
            continue
        if not key.strip() or is_quoted_yaml_scalar(value):
            continue
        plain_indent = key_indent
        if reserved_error(value, line_number):
            continue
        # A plain scalar cannot end in ':' or contain a colon followed
        # by whitespace. Foo:Bar, URLs and times remain plain scalars.
        # A colon followed by a tab is already reported as a tab error.
        if not tab_error and (": " in value or value.endswith(":")):
            rel_path = path.relative_to(REPO_ROOT)
            errors.append(
                f"Unquoted YAML scalar with ': ' or trailing ':' "
                f"in {rel_path}:{line_number}"
            )
    if flow is not None:
        rel_path = path.relative_to(REPO_ROOT)
        errors.append(
            f"Malformed YAML flow collection in {rel_path}:{flow.first_line}"
        )
    return errors


def source_metadata_ok(path: Path) -> bool:
    """True only for a regular file inside the KB sources tree.

    An absolute path, or a directory, that merely exists is not source
    metadata for the paper, however real the target is.
    """

    resolved = path.resolve()
    return resolved.is_file() and resolved.is_relative_to(SOURCES_DIR.resolve())


def parse_metadata_fields(
    lines: list[str], errors: list[str] | None = None, where: str = "metadata"
) -> dict[str, str]:
    """Parse top-level ``key: value`` fields from a source metadata file.

    Values are read like paper frontmatter: a trailing YAML comment is
    dropped and quoting is removed, so ``bibkey: "K" # note`` reads ``K``.
    A repeated key is invalid YAML, as in frontmatter: the last value
    wins in the returned mapping, but each repeat is appended to
    ``errors`` (when given) instead of silently keeping only one value —
    otherwise a stale first ``bibkey`` hidden by a correct second one
    passes lint while other YAML readers may take either.
    """

    fields: dict[str, str] = {}
    for key, value in _joined_yaml_fields(lines):
        if key in fields and errors is not None:
            errors.append(f"Duplicate metadata key {key!r} in {where}")
        fields[key] = _unquote_yaml_scalar(strip_yaml_comment(value))
    return fields


def _read_utf8(path: Path, errors: list[str]) -> str | None:
    """Read a KB file, reporting non-UTF-8 bytes as a lint error.

    One stray Latin-1 byte in a page or metadata file otherwise
    aborted the whole lint run with a UnicodeDecodeError traceback
    and no other page was checked.
    """

    try:
        return path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        errors.append(f"File is not valid UTF-8: {path.relative_to(REPO_ROOT)}")
        return None


def lint_source_metadata(reference_keys: set[str]) -> list[str]:
    """Lint source metadata YAML files for scalar safety and key identity.

    Paper pages are rejected when their key has no BibTeX entry or their
    ``bibkey`` disagrees with the file name; source metadata carries the
    same key in its directory name and ``bibkey`` field, so it gets the
    same checks instead of passing on scalar safety alone.
    """

    errors: list[str] = []
    # A metadata file saved as metadata.yaml (or METADATA.YML) is the same
    # metadata -- a paper's source_metadata may point straight at it and
    # source_metadata_ok accepts it -- so globbing only */metadata.yml
    # left it entirely unlinted, like the .MD paper pages before.
    key_dirs = sorted(path for path in SOURCES_DIR.iterdir() if path.is_dir()) \
        if SOURCES_DIR.is_dir() else []
    metadata_paths = sorted(
        path
        for key_dir in key_dirs
        for path in key_dir.iterdir()
        if path.is_file() and path.name.lower() in ("metadata.yml", "metadata.yaml")
    )
    # Two spellings in one key directory (metadata.yml beside
    # metadata.yaml, or a case variant) are ambiguous: scaffold refuses
    # to pick one and review points at only one, so the other drifts
    # unnoticed even when both currently lint clean individually.
    by_directory: dict[Path, list[Path]] = {}
    for metadata_path in metadata_paths:
        by_directory.setdefault(metadata_path.parent, []).append(metadata_path)
    for directory, paths in sorted(by_directory.items()):
        if len(paths) > 1:
            names = ", ".join(sorted(path.name for path in paths))
            errors.append(
                "Duplicate source metadata files in "
                f"{directory.relative_to(REPO_ROOT)}: {names}; keep one spelling"
            )
    # Two key directories differing only by case (Smith2020 beside
    # smith2020) collide on case-insensitive filesystems and scaffold
    # refuses to scaffold beside either spelling, yet each linted clean
    # when references.json carried both spellings as entries. The
    # duplicate paper-page check already rejects the analogous pair.
    seen_dirs: dict[str, Path] = {}
    for key_dir in key_dirs:
        folded = key_dir.name.casefold()
        if folded in seen_dirs:
            errors.append(
                f"Duplicate source directory for {key_dir.name}: "
                f"{seen_dirs[folded].relative_to(REPO_ROOT)} and "
                f"{key_dir.relative_to(REPO_ROOT)}"
            )
        else:
            seen_dirs[folded] = key_dir
    for metadata_path in metadata_paths:
        text = _read_utf8(metadata_path, errors)
        if text is None:
            continue
        lines = text.splitlines()
        errors.extend(lint_plain_yaml_scalars(metadata_path, lines))
        key = metadata_path.parent.name
        rel_path = metadata_path.relative_to(REPO_ROOT)
        if key not in reference_keys:
            errors.append(f"Source metadata without matching BibTeX key: {rel_path}")
        bibkey = parse_metadata_fields(
            lines, errors, rel_path.as_posix()
        ).get("bibkey")
        if not bibkey or bibkey.removesuffix("\n") != key:
            errors.append(
                f"Source metadata bibkey mismatch in {rel_path}: "
                f"expected {key}, found {bibkey or '<missing>'}"
            )
    return errors


def _code_span_close(line: str, width: int, start: int = 0) -> int:
    """A code span closes on a run of exactly the opening width."""
    for run in re.finditer(r"`+", line[start:]):
        if run.end() - run.start() == width:
            return start + run.start()
    return -1


def without_fenced_blocks(text: str) -> str:
    """Return the text with fenced code blocks removed.

    A required heading quoted inside a ``` fence is example text, not a
    heading the rendered page has, so it must not satisfy the check below.
    An unterminated fence hides the rest of the file, as it does when
    rendered. HTML comments are stripped for the same reason: a heading
    inside `<!-- ... -->` is not on the rendered page either, and an
    unterminated comment hides the rest of the file.
    """
    visible: list[str] = []
    fence: tuple[str, int] | None = None
    # Raw HTML block state: "" ends at a blank line (CommonMark type 6),
    # a tag name ends at its closing tag (script/pre/style/textarea).
    html_block: str | None = None
    in_html_comment = False
    code_span_run = 0
    in_indented_code = False
    previous_blank = True
    lines = text.splitlines()
    for line_index, line in enumerate(lines):
        kept_seed = ""
        was_blank = previous_blank
        previous_blank = not line.strip()
        if html_block is not None and fence is None:
            # Inside a raw HTML block a heading-shaped line is literal
            # HTML text, not a rendered section heading.
            if html_block == "" and not line.strip():
                html_block = None
                visible.append(line)
            elif html_block in {"?>", "]]>", ">"}:
                if html_block in line:
                    html_block = None
            elif html_block and f"</{html_block}>" in line.lower():
                html_block = None
            continue
        if fence is None and not in_html_comment and not code_span_run:
            html_start = re.match(
                r" {0,3}</?(script|pre|style|textarea|address|article|aside|"
                r"base|basefont|blockquote|body|caption|center|col|colgroup|"
                r"dd|details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|"
                r"footer|form|frame|frameset|h[1-6]|head|header|hr|html|"
                r"iframe|legend|li|link|main|menu|menuitem|nav|noframes|ol|"
                r"optgroup|option|p|param|search|section|summary|table|tbody|"
                r"td|tfoot|th|thead|title|tr|track|ul)(?:[ \t>]|/>|$)",
                line, re.IGNORECASE)
            if html_start:
                tag = html_start.group(1).lower()
                html_block = tag if tag in {
                    "script", "pre", "style", "textarea"} else ""
                if html_block and f"</{html_block}>" in line.lower():
                    html_block = None
                continue
            raw_start = re.match(r" {0,3}(<\?|<!\[CDATA\[|<![A-Z])", line)
            if raw_start:
                html_block = {"<?": "?>", "<![CDATA[": "]]>"}.get(
                    raw_start.group(1), ">")
                if html_block in line[raw_start.end():]:
                    html_block = None
                continue
            previous_line = lines[line_index - 1] if line_index else ""
            if (was_blank or re.match(
                    r" {0,3}(?:#{1,6}(?:[ \t]|$)|(?:[-*_][ \t]*){3,}$)",
                    previous_line)) and re.fullmatch(
                    r" {0,3}(?:</[A-Za-z][A-Za-z0-9-]*[ \t]*>"
                    r"|<[A-Za-z][A-Za-z0-9-]*"
                    r"(?:[ \t]+(?:[^<>\"']|\"[^\"]*\"|'[^']*')*?)?/?>)[ \t]*",
                    line):
                html_block = ""
                continue
        if fence is None and code_span_run:
            # Inside a code span opened on an earlier line: a `<!--`
            # here is literal text. A blank line ends the paragraph (and
            # the span); otherwise only the matching backtick run closes
            # it, and comment stripping resumes after that run.
            if not line.strip():
                code_span_run = 0
            else:
                close = _code_span_close(line, code_span_run)
                if close == -1:
                    visible.append(line)
                    continue
                prefix = line[: close + code_span_run]
                line = line[close + code_span_run:]
                code_span_run = 0
                if not line:
                    visible.append(prefix)
                    continue
                # Fall through with the remainder; prefix is kept below
                # by seeding the comment-stripping loop with it.
                kept_seed = prefix
        if fence is None and not in_html_comment and not code_span_run:
            # An indented code block (four or more columns after a blank
            # line; it cannot interrupt a paragraph) is literal text: a
            # `<!--` documenting the comment syntax there opens no
            # comment, and treating it as one swallowed every heading
            # after the block.
            indent_columns = len(
                line[: len(line) - len(line.lstrip(" \t"))].expandtabs(4)
            )
            # A heading, thematic break, setext underline or fence line
            # also ends any paragraph, so indented code may follow it
            # with no blank line between.
            previous_line = lines[line_index - 1] if line_index else ""
            after_block = was_blank or bool(re.match(
                r" {0,3}(?:#{1,6}(?:[ \t]|$)|(?:[-*_][ \t]*){3,}$|"
                r"=+\s*$|`{3,}|~{3,})", previous_line))
            if in_indented_code or (indent_columns >= 4 and after_block):
                if not line.strip() or indent_columns >= 4:
                    in_indented_code = True
                    visible.append(line)
                    continue
                in_indented_code = False
        if fence is None:
            # Strip HTML comment spans (possibly several per line, possibly
            # spanning lines) before fence/heading detection, so a fence
            # opener inside a comment cannot open a fence either.
            kept: list[str] = [kept_seed] if kept_seed else []
            rest = line
            while rest:
                if in_html_comment:
                    end = rest.find("-->")
                    if end == -1:
                        rest = ""
                    else:
                        in_html_comment = False
                        rest = rest[end + 3:]
                else:
                    start = rest.find("<!--")
                    # A `<!--` inside an inline code span is literal
                    # text (prose documenting the comment syntax), not a
                    # comment opener: treating it as one swallowed every
                    # heading after it until some later `-->`.
                    tick = rest.find("`")
                    if tick != -1 and (start == -1 or tick < start):
                        run = 0
                        while tick + run < len(rest) and rest[tick + run] == "`":
                            run += 1
                        close = _code_span_close(rest, run, tick + run)
                        if close != -1:
                            kept.append(rest[: close + run])
                            rest = rest[close + run :]
                            continue
                        # No close on this line: the span may wrap to a
                        # following line (before the paragraph ends), in
                        # which case the rest of this line is code and a
                        # `<!--` in it is literal. With no closing run
                        # ahead, the backtick is literal text and a
                        # comment after it is still a comment.
                        wraps = False
                        for index in range(line_index + 1, len(lines)):
                            following = lines[index]
                            # A new block ends the paragraph. Its backticks
                            # cannot close an earlier inline span.
                            if not following.strip() or re.match(
                                r" {0,3}(?:#{1,6}(?:\s|$)|`{3,}|~{3,})", following
                            ):
                                break
                            if _code_span_close(following, run) != -1:
                                wraps = True
                                break
                        if not wraps:
                            kept.append(rest[: tick + run])
                            rest = rest[tick + run :]
                            continue
                        code_span_run = run
                        kept.append(rest)
                        rest = ""
                        continue
                    if start == -1:
                        kept.append(rest)
                        rest = ""
                    else:
                        kept.append(rest[:start])
                        in_html_comment = True
                        rest = rest[start + 4:]
            line = "".join(kept)
        stripped = line.lstrip()
        run = 0
        # A fence may be indented by at most three spaces; four or more
        # (or a tab) make the line an indented code block, whose ``` is
        # literal text that opens and closes nothing -- treating it as a
        # fence hid every required heading after it. A backtick fence's
        # info string also may not contain backticks (```foo`bar is a
        # paragraph); a tilde fence's may.
        indent = len(line[: len(line) - len(stripped)].expandtabs(4))
        if indent < 4 and stripped[:1] in ("`", "~"):
            while run < len(stripped) and stripped[run] == stripped[0]:
                run += 1
            if fence is None and stripped[0] == "`" and "`" in stripped[run:]:
                run = 0
        if fence is None:
            # CommonMark: a backtick fence's info string may not contain
            # backticks (```a`b is a paragraph with a code span, not a
            # fence opener swallowing the headings after it). A tilde
            # fence's info string may.
            if run >= 3 and not (
                stripped[0] == "`" and "`" in stripped[run:]
            ):
                fence = (stripped[0], run)
                code_span_run = 0
                continue
        else:
            # Per CommonMark a fence closes only on a run of the same
            # character at least as long as the opening run, so a
            # four-backtick fence quoting a ``` example is not closed
            # by the inner three-backtick lines. A closing fence also
            # may not carry an info string: ``` notaclose is content.
            if (
                run >= fence[1]
                and stripped[0] == fence[0]
                and not stripped[run:].strip()
            ):
                fence = None
            continue
        visible.append(line)
    return "\n".join(visible)


def lint_paper_pages(reference_keys: set[str]) -> tuple[list[str], list[str], set[str]]:
    """Lint paper pages and collect structural errors and warnings."""

    errors: list[str] = []
    warnings: list[str] = []
    page_keys: set[str] = set()
    seen_pages: dict[str, Path] = {}

    for paper_path in paper_page_paths():
        if paper_path.name.lower() == "readme.md":
            continue
        key = paper_path.stem
        page_keys.add(key)
        folded = key.casefold()
        if folded in seen_pages:
            # Key.md beside Key.MD (or a stem case variant): both
            # spellings lint as the key's page, they collide on
            # case-insensitive filesystems, and which one a reader
            # gets is filesystem-dependent.
            errors.append(
                f"Duplicate paper page for {key}: "
                f"{seen_pages[folded].relative_to(REPO_ROOT)} and "
                f"{paper_path.relative_to(REPO_ROOT)}")
        else:
            seen_pages[folded] = paper_path
        if key not in reference_keys:
            errors.append(f"Paper page without matching BibTeX key: {paper_path.relative_to(REPO_ROOT)}")

        text = _read_utf8(paper_path, errors)
        if text is None:
            continue
        normalized = text.replace("\r\n", "\n").replace("\r", "\n")
        normalized = normalized.removeprefix("\ufeff")
        opening = re.match(r"---[ \t]*\n", normalized)
        body_text = text
        if opening:
            span = _frontmatter_span(normalized)
            if span is None:
                errors.append(f"Paper page has unterminated frontmatter: {paper_path.relative_to(REPO_ROOT)}")
            else:
                frontmatter_lines = normalized[span[0]:span[1]].splitlines()
                errors.extend(lint_plain_yaml_scalars(paper_path, frontmatter_lines))
                # Required headings must be in the rendered body: a
                # heading-shaped YAML comment inside the frontmatter
                # block is not a section of the page.
                body_text = normalized[span[2]:]
        frontmatter = parse_frontmatter(
            text, errors, paper_path.relative_to(REPO_ROOT).as_posix()
        )
        bibkey = frontmatter.get("bibkey")
        if not bibkey or bibkey.removesuffix("\n") != key:
            errors.append(
                f"Paper page bibkey mismatch in {paper_path.relative_to(REPO_ROOT)}: "
                f"expected {key}, found {bibkey or '<missing>'}"
            )

        source_metadata = frontmatter.get("source_metadata")
        if source_metadata:
            anchored = Path(source_metadata).anchor or PureWindowsPath(source_metadata).anchor
            resolved = None
            if not anchored:
                try:
                    candidate = (paper_path.parent / source_metadata).resolve()
                    if source_metadata_ok(candidate):
                        resolved = candidate
                except (OSError, ValueError, RuntimeError):
                    # Broken paths, including symlink loops, are lint errors.
                    pass
            if anchored:
                # An absolute path names the author's own checkout: it
                # resolves (and linted clean) only on that machine and
                # breaks in every other clone. Scaffold writes the
                # repo-relative spelling, so require that.
                errors.append(
                    f"source_metadata in {paper_path.relative_to(REPO_ROOT)} "
                    f"must be a relative path: {source_metadata}"
                )
            elif resolved is None:
                errors.append(
                    f"Missing source_metadata target in {paper_path.relative_to(REPO_ROOT)}: {source_metadata}"
                )
            elif resolved.parent.name != key or resolved.name.lower() not in {
                # Case-insensitive like lint_source_metadata/review_context:
                # METADATA.YML is the same metadata file.
                "metadata.yml",
                "metadata.yaml",
            }:
                # Existing inside the sources tree is not enough: pointing
                # at another key's metadata (a copy-paste from a sibling
                # page) attaches that paper's source record to this page,
                # and its bibkey disagrees with this page's key.
                errors.append(
                    f"source_metadata in {paper_path.relative_to(REPO_ROOT)} "
                    f"does not point at {key}'s own metadata file: {source_metadata}"
                )
        else:
            warnings.append(f"Paper page missing source_metadata: {paper_path.relative_to(REPO_ROOT)}")

        visible_text = without_fenced_blocks(body_text)
        for heading in REQUIRED_PAPER_HEADINGS:
            if not has_required_heading(visible_text, heading):
                errors.append(
                    f"Paper page missing required heading in {paper_path.relative_to(REPO_ROOT)}: {heading}"
                )

    return errors, warnings, page_keys



_UNRESERVED = frozenset(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-._~"
)


def _normalize_percent(text: str) -> str:
    """Decode percent-encoded unreserved chars; uppercase the rest.

    ``%7E`` is ``~`` (RFC 3986 normalization), while a reserved
    encoding such as ``%2F`` stays encoded -- it is not a separator --
    with its hex case folded (``%2f`` is ``%2F``).
    """
    def replace(match: re.Match[str]) -> str:
        char = chr(int(match.group(1), 16))
        return char if char in _UNRESERVED else "%" + match.group(1).upper()

    return re.sub(r"%([0-9A-Fa-f]{2})", replace, text)


def _percent_encode_non_ascii(text: str) -> str:
    return "".join(
        char if ord(char) < 128 else "".join(
            f"%{byte:02X}" for byte in char.encode("utf-8"))
        for char in text)


def _remove_dot_segments(path: str) -> str:
    """RFC 3986 dot-segment removal: ``/a/./b`` and ``/a/c/../b`` are ``/a/b``."""
    output: list[str] = []
    for segment in path.split("/"):
        if segment == ".":
            continue
        if segment == "..":
            if output and output != [""]:
                output.pop()
            continue
        output.append(segment)
    result = "/".join(output)
    if path.startswith("/") and not result.startswith("/"):
        result = "/" + result
    return result

def _canonical_url_key(url: str) -> str:
    """Comparison key for duplicate detection.

    Scheme and host are case-insensitive, a default port names the same
    origin, and a trailing slash on the path (committed pages carry
    both spellings, e.g. ``.../report/2026/164/``) is the same paper
    page; comparing the raw string let those duplicates through. Path
    case, query, and fragment stay significant.
    """

    url = url.strip()
    try:
        parts = urlsplit(url)
        port = parts.port
    except ValueError:
        return url.rstrip("/")
    if not parts.netloc:
        return url.rstrip("/")
    # A trailing dot is the fully-qualified spelling of the same host.
    host = _normalize_percent(parts.hostname or "").lower().removesuffix(".")
    if not host.isascii():
        # The Unicode and punycode spellings name the same host
        # (münchen.de is xn--mnchen-3ya.de); fold to IDNA so pages
        # citing one paper under each spelling read as duplicates.
        try:
            host = host.encode("idna").decode("ascii")
        except UnicodeError:
            pass
    if ":" in host:
        host = f"[{host}]"
    scheme = parts.scheme.lower()
    default_port = {"http": 80, "https": 443}.get(scheme)
    if scheme in {"http", "https"} and port in (None, default_port):
        scheme = "https"
        port = None
    netloc = host if port in (None, default_port) else f"{host}:{port}"
    if parts.username:
        auth = _normalize_percent(_percent_encode_non_ascii(parts.username))
        if parts.password:
            auth += f":{_normalize_percent(_percent_encode_non_ascii(parts.password))}"
        netloc = f"{auth}@{netloc}"
    path = _remove_dot_segments(
        _normalize_percent(_percent_encode_non_ascii(parts.path)))
    return urlunsplit((
        scheme, netloc, path.rstrip("/"),
        _normalize_percent(_percent_encode_non_ascii(parts.query)),
        _normalize_percent(_percent_encode_non_ascii(parts.fragment)),
    ))


def lint_duplicate_canonical_urls() -> list[str]:
    """Detect duplicate canonical_url values across pages and metadata.

    Scaffold writes the same canonical_url into the paper page and
    ``sources/<key>/metadata.yml``, and some pages carry it only in
    metadata: scanning pages alone let two keys naming one URL in
    metadata lint clean. A page and its own metadata agreeing is the
    normal scaffolded state, so duplicates are judged across distinct
    BibTeX keys. The same key's page and metadata naming different
    URLs is the opposite disagreement: the two records for one key
    point at different papers, so that is reported too.
    """

    seen: dict[str, tuple[str, Path]] = {}
    own: dict[str, tuple[str, Path, str]] = {}
    errors: list[str] = []

    def rel(candidate: Path) -> Path:
        try:
            return candidate.relative_to(REPO_ROOT)
        except ValueError:
            return candidate

    def record(bibkey: str, path: Path, url: str | None) -> None:
        if not url:
            return
        key = _canonical_url_key(url)
        previous_own = own.get(bibkey)
        if previous_own is None:
            own[bibkey] = (key, path, url)
        elif previous_own[0] != key:
            errors.append(
                f"canonical_url mismatch for {bibkey} across "
                f"{rel(previous_own[1])} and {rel(path)}: "
                f"{previous_own[2]} vs {url}"
            )
        previous = seen.get(key)
        if previous is None:
            seen[key] = (bibkey, path)
        elif previous[0] != bibkey:
            errors.append(
                "Duplicate canonical_url across "
                f"{rel(previous[1])} and {rel(path)}: {url}"
            )

    for paper_path in paper_page_paths():
        if paper_path.name.lower() == "readme.md":
            continue
        # Unreadable pages are reported by lint_paper_pages; here they
        # simply contribute no canonical_url to compare.
        try:
            page_text = paper_path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        frontmatter = parse_frontmatter(page_text)
        record(paper_path.stem, paper_path, frontmatter.get("canonical_url"))
    if SOURCES_DIR.is_dir():
        for key_dir in sorted(SOURCES_DIR.iterdir()):
            if not key_dir.is_dir():
                continue
            for metadata_path in sorted(key_dir.iterdir()):
                if not (metadata_path.is_file()
                        and metadata_path.name.lower()
                        in ("metadata.yml", "metadata.yaml")):
                    continue
                try:
                    lines = metadata_path.read_text(
                        encoding="utf-8").splitlines()
                except UnicodeDecodeError:
                    continue
                fields = parse_metadata_fields(lines)
                record(key_dir.name, metadata_path,
                       fields.get("canonical_url"))
    return errors


class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


class _SingleFlagAction(argparse.Action):
    """Set a flag once, refusing a repeated spelling."""

    def __init__(self, option_strings, dest, default=False, required=False, help=None):
        super().__init__(option_strings=option_strings, dest=dest, nargs=0,
                         const=True, default=default, required=required, help=help)

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)

def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""

    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--references-json",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_REFERENCES_JSON,
        help="Path to the generated references.json file",
    )
    parser.add_argument(
        "--citations-json",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_CITATIONS_JSON,
        help="Path to the generated lean-citations.json file",
    )
    parser.add_argument(
        "--bib",
        action=_SingleValueAction,
        type=Path,
        default=DEFAULT_BIB_PATH,
        help="Fallback path to references.bib if references.json does not exist",
    )
    parser.add_argument(
        "--strict-cited-pages",
        action=_SingleFlagAction,
        help="Fail if any cited BibTeX key lacks a paper page",
    )
    parser.add_argument(
        "--use-generated-indexes",
        action=_SingleFlagAction,
        help="Read generated references/citations JSON instead of source files",
    )
    return parser.parse_args()


def main() -> int:
    """Entry point."""

    args = parse_args()
    try:
        bib_path = args.bib.resolve()
        if args.use_generated_indexes:
            reference_keys = load_reference_keys(args.references_json.resolve(), bib_path)
            cited_keys = load_cited_keys(args.citations_json.resolve())
        else:
            reference_keys = load_reference_keys_from_bib(bib_path)
            cited_keys = extract_cited_keys(DEFAULT_LEAN_ROOT, reference_keys)
    except (OSError, ValueError, RuntimeError) as error:
        raise SystemExit(f"Cannot load kb lint inputs: {error}") from error

    errors, warnings, page_keys = lint_paper_pages(reference_keys)
    errors.extend(lint_duplicate_canonical_urls())
    errors.extend(lint_source_metadata(reference_keys))

    missing_cited_pages = sorted(cited_keys - page_keys)
    if args.strict_cited_pages and missing_cited_pages:
        errors.extend(f"Missing paper page for cited key: {key}" for key in missing_cited_pages)
    else:
        warnings.extend(f"Missing paper page for cited key: {key}" for key in missing_cited_pages)

    if warnings:
        print("Warnings:")
        for warning in warnings:
            print(f"  - {warning}")

    if errors:
        print("\nErrors:")
        for error in errors:
            print(f"  - {error}")
        return 1

    print("Knowledge base lint passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
