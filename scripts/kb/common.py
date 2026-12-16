#!/usr/bin/env python3
"""Shared helpers for ArkLib knowledge-base scripts."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import json
import re


REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_BIB_PATH = REPO_ROOT / "website" / "blueprint" / "src" / "references.bib"
DEFAULT_REFERENCES_JSON = REPO_ROOT / "docs" / "kb" / "_generated" / "references.json"
DEFAULT_CITATIONS_JSON = REPO_ROOT / "docs" / "kb" / "_generated" / "lean-citations.json"
DEFAULT_DECLARATIONS_JSON = REPO_ROOT / "docs" / "kb" / "_generated" / "declarations.json"
DEFAULT_DEDUP_REPORT = REPO_ROOT / "docs" / "kb" / "_generated" / "dedup-report.md"
DEFAULT_LEAN_ROOT = REPO_ROOT / "ArkLib"
DEFAULT_LEAN_ROOTS = [DEFAULT_LEAN_ROOT]


def _matching_brace(value: str, open_index: int) -> int:
    """Index of the unescaped ``}`` matching the ``{`` at ``open_index``.

    Returns -1 when the braces never balance.
    """
    depth = 0
    for index in range(open_index, len(value)):
        if _is_escaped(value, index):
            continue
        if value[index] == "{":
            depth += 1
        elif value[index] == "}":
            depth -= 1
            if depth == 0:
                return index
    return -1


def _unwrap_latex_url(value: str) -> str:
    """Strip LaTeX/BibTeX wrappers from a url or doi field value.

    Exports spell the field ``\\url{https://...}``,
    ``\\href{https://...}{text}``, or protect it with an extra brace
    layer (``{{https://...}}``, preserved by the bib parser as a
    leading ``{``); the wrapper is markup, not part of the reference.
    Only a wrapper spanning the whole value is stripped: a trailing
    braced group after ``\\url{...}`` / ``\\href{...}{...}`` is not
    part of the wrapper, and folding it into the reference (the old
    greedy ``\\url`` match emitted ``https://...} {mirror``) invents
    a URL that resolves nowhere, where the same field with unbraced
    trailing text was already left literal.
    """
    value = value.strip()
    while True:
        if value.startswith("\\href{"):
            # Brace-balanced scan: the URL itself may carry a braced
            # segment (https://example.com/a{b}), which a [^{}]+
            # pattern refused, emitting the whole \href literally.
            close = _matching_brace(value, 5)
            if close != -1 and value[close + 1:close + 2] == "{":
                text_close = _matching_brace(value, close + 1)
                if text_close == len(value) - 1:
                    value = value[6:close].strip()
                    continue
            return value
        if value.startswith("\\url{"):
            close = _matching_brace(value, 4)
            if close == len(value) - 1:
                value = value[5:close].strip()
                continue
            return value
        if value.startswith("{") and value.endswith("}"):
            depth = 0
            outer = True
            for index, char in enumerate(value):
                if char == "{":
                    depth += 1
                elif char == "}":
                    depth -= 1
                    if depth == 0 and index != len(value) - 1:
                        outer = False
                        break
            if outer and depth == 0:
                value = value[1:-1].strip()
                continue
        return value


def resolve_bib_key(key: str, entries: dict) -> str | None:
    """Prefer an exact key, then a single match under BibTeX ASCII case folding."""
    if key in entries:
        return key
    folded = key.translate(_ASCII_LOWER)
    matches = [name for name in entries if name.translate(_ASCII_LOWER) == folded]
    if len(matches) > 1:
        raise SystemExit(f"Ambiguous BibTeX key {key!r}: {', '.join(sorted(matches))}")
    return matches[0] if matches else None


def canonical_url(entry: dict[str, object]) -> str:
    """Use the unwrapped URL or, when absent, the DOI resolver for the entry."""
    # Only a string field names a reference: a null/number/list url or
    # doi in a malformed references payload otherwise stringified into
    # a published link (`None`, `https://doi.org/True`) instead of
    # falling through to the other field or to no reference at all.
    raw_url = entry.get("url", "")
    url = _unwrap_latex_url(raw_url) if isinstance(raw_url, str) else ""
    if url:
        return url
    raw_doi = entry.get("doi", "")
    doi = _unwrap_latex_url(raw_doi) if isinstance(raw_doi, str) else ""
    doi = re.sub(
        r"^(?:https?://)?(?:dx\.)?doi\.org/|^(?:urn:)?doi:\s*",
        "",
        doi,
        flags=re.IGNORECASE,
    )
    return f"https://doi.org/{doi}" if doi else ""


@dataclass(frozen=True)
class BibEntry:
    """Structured view of one BibTeX entry."""

    key: str
    entry_type: str
    fields: dict[str, str]

    def to_json(self) -> dict[str, object]:
        authors_text = self.fields.get("author", "")
        authors = split_authors(authors_text)
        result: dict[str, object] = {
            "key": self.key,
            "entry_type": self.entry_type,
            "authors": authors,
            "authors_text": authors_text,
            "title": self.fields.get("title", ""),
            "year": self.fields.get("year", ""),
            "venue": self.fields.get("journal") or self.fields.get("booktitle", ""),
            "url": self.fields.get("url", ""),
            "doi": self.fields.get("doi", ""),
            "fields": self.fields,
        }
        return result


_ASCII_LOWER = str.maketrans(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ", "abcdefghijklmnopqrstuvwxyz"
)


def split_authors(authors_text: str) -> list[str]:
    """Split a BibTeX author list on top-level ``and`` separators only.

    A braced corporate author such as ``{Smith and Wesson}`` is one author:
    BibTeX protects the ``and`` inside braces, so splitting on every
    ``" and "`` would invent two authors with unbalanced braces.
    """

    authors: list[str] = []
    depth = 0
    start = 0
    i = 0
    while i < len(authors_text):
        char = authors_text[i]
        if char == "\\":
            i += 2
            continue
        if char == "{":
            depth += 1
        elif char == "}" and depth:
            depth -= 1
        elif depth == 0 and char in " \t\r\n\f\v":
            # The BibTeX separator is whitespace + "and" + whitespace,
            # and any ASCII whitespace counts: a wrapped author list
            # ("Smith, John\nand Doe, Jane", tab- or CRLF-separated)
            # is two authors, not one author whose name contains the
            # separator. Only ASCII whitespace is BibTeX layout (see
            # normalize_space), so a non-breaking space stays content.
            separator = re.match(r"[ \t\r\n\f\v]+and[ \t\r\n\f\v]+",
                                 authors_text[i:])
            if separator:
                authors.append(authors_text[start:i].strip())
                i += separator.end()
                start = i
                continue
        i += 1
    authors.append(authors_text[start:].strip())
    # BibTeX's `and others` is an et-al marker, not an author named
    # "others" (the committed bibliography uses it for Guruswami et al.,
    # which references.json listed with a fictitious second author).
    return [author for author in authors if author and author != "others"]


def _is_escaped(text: str, index: int) -> bool:
    """True when the character at ``index`` is backslash-escaped.

    Parity matters: in ``title={a \\}`` the doubled backslash is itself
    escaped, so the ``}`` closes the value; checking only the previous
    character treated that brace as escaped and swallowed the entry.
    """

    backslashes = 0
    i = index - 1
    while i >= 0 and text[i] == "\\":
        backslashes += 1
        i -= 1
    return backslashes % 2 == 1


def load_bib_entries(path: Path = DEFAULT_BIB_PATH) -> list[BibEntry]:
    """Parse a BibTeX file using a small brace-aware parser.

    ``@string`` definitions are macros, not entries: a bare field value
    naming one expands to its definition. ``@comment`` and ``@preamble``
    blocks are skipped rather than catalogued as entries.
    """

    text = path.read_text(encoding="utf-8")
    entries: list[BibEntry] = []
    macros: dict[str, str] = {}
    i = 0
    while True:
        start = text.find("@", i)
        if start == -1:
            break
        i = start + 1
        while i < len(text) and text[i].isspace():
            i += 1
        type_start = i
        while i < len(text) and (text[i].isalnum() or text[i] in "_-"):
            i += 1
        entry_type = text[type_start:i].strip().lower()
        if entry_type == "comment":
            # BibTeX also allows @comment without braces: the rest of the
            # line is the comment. Scanning on would catalogue an entry
            # mentioned in that comment as a real reference.
            probe = i
            while probe < len(text) and text[probe] in " \t":
                probe += 1
            if probe >= len(text) or text[probe] not in "{(":
                newline = text.find("\n", i)
                i = len(text) if newline == -1 else newline + 1
                continue
        type_end = i
        while i < len(text) and text[i].isspace():
            i += 1
        if i >= len(text):
            # EOF right after `@type` is a truncated entry header:
            # truncation one character later, inside the braces,
            # already raises as an unterminated entry below, while
            # ending here silently dropped the entry from the export.
            raise ValueError(f"Unterminated BibTeX entry: @{entry_type}")
        # BibTeX entries may be delimited by parentheses instead of braces:
        # @article(key, ...). Requiring "{" silently dropped such entries.
        if text[i] not in "{(":
            # `@type key, ...}` is an entry header missing its opening
            # brace; skipping it dropped the entry silently. Free text
            # mentioning `@` does not have that shape: an email address
            # has no whitespace between the type and what follows, and
            # prose after `@type` is not a key followed by a comma.
            probe = i
            while probe < len(text) and text[probe] not in ",{}()#%~\\\"'= \t\r\n":
                probe += 1
            key_probe = text[i:probe]
            while probe < len(text) and text[probe] in " \t":
                probe += 1
            truncated = False
            if entry_type and i > type_end and key_probe:
                tail = probe
                while tail < len(text) and text[tail].isspace():
                    tail += 1
                if tail >= len(text):
                    # EOF after `@type key`: the header was cut a few
                    # characters later than EOF after `@type`, and the
                    # entry dropped just as silently.
                    truncated = True
                elif probe < len(text) and (text[probe] == ","
                        or (entry_type in {"string", "preamble"}
                            and text[probe] == "=")):
                    truncated = True
                elif probe < len(text):
                    # `@type key title = {...}` lost the comma with the
                    # brace: a field assignment right after the key is a
                    # header, not prose (prose words are not followed
                    # by `=`).
                    assign = probe
                    while assign < len(text) and (text[assign].isalnum()
                            or text[assign] in "_-"):
                        assign += 1
                    equals = assign
                    while equals < len(text) and text[equals] in " \t":
                        equals += 1
                    truncated = (assign > probe and equals < len(text)
                                 and text[equals] == "=")
            if truncated:
                raise ValueError(
                    f"BibTeX entry missing opening brace: @{entry_type} {key_probe}")
            continue
        if not entry_type or not entry_type[0].isalpha():
            # `@{k, ...}` / `@123{k, ...}` is not a BibTeX entry; it was
            # catalogued with entry_type "" / "123" and exported as such.
            raise ValueError(
                f"BibTeX entry type missing or invalid: @{entry_type}{{...}}"
            )
        closer = "}" if text[i] == "{" else ")"
        i += 1
        if entry_type in {"comment", "preamble", "string"}:
            # These BibTeX directives are not bibliography entries and have
            # no citation key: scanning for the first comma would swallow
            # the following entry into a bogus key. Skip the balanced body
            # (BibTeX requires braces to balance, even inside quotes).
            # ``@string`` bodies define macros that bare field values expand.
            # A parenthesis-delimited directive (@string(...)) ends at the
            # first ")" outside braces; counting only braces would swallow
            # every following entry.
            body_start = i
            depth = 0
            closed = False
            # Scan the directive body the way the entry scan below scans
            # an entry body: an escaped brace is literal text, and a
            # brace inside a quoted value (depth 0) is content, not
            # structure. Counting braces blindly ended @string at the
            # "}" of "a}b" (cataloguing the macro truncated) and never
            # closed @string{foo = {a \{ b}}, whose \{ it counted as
            # an opener. @comment text is not a value, so its quotes
            # stay literal; only its escaped braces are honoured.
            in_quote = False
            quote_depth = 0
            while i < len(text):
                char = text[i]
                if in_quote:
                    if _is_escaped(text, i):
                        pass
                    elif char == "{":
                        quote_depth += 1
                    elif char == "}" and quote_depth:
                        quote_depth -= 1
                    elif char == '"' and not quote_depth:
                        in_quote = False
                elif (
                    entry_type != "comment"
                    and char == '"'
                    and not _is_escaped(text, i)
                    and depth == 0
                ):
                    in_quote = True
                    quote_depth = 0
                elif not _is_escaped(text, i):
                    if char == "{":
                        depth += 1
                    elif char == "}":
                        if closer == "}" and depth == 0:
                            i += 1
                            closed = True
                            break
                        depth = max(0, depth - 1)
                    elif char == closer and depth == 0:
                        i += 1
                        closed = True
                        break
                i += 1
            if not closed:
                # A truncated directive would otherwise swallow every
                # following entry into its body and drop them silently.
                raise ValueError(f"Unterminated BibTeX @{entry_type} block")
            if entry_type == "string":
                defined = parse_bib_fields(text[body_start : i - 1], macros)
                repeated = sorted(name for name in defined if name in macros)
                if repeated:
                    raise ValueError(
                        f"Duplicate BibTeX @string macro(s): {', '.join(repeated)}"
                    )
                macros.update(defined)
            continue
        key_start = i
        while i < len(text) and text[i] not in (",", closer):
            i += 1
        key = text[key_start:i].strip()
        if i >= len(text):
            raise ValueError(f"Unterminated BibTeX entry: {key or '<missing key>'}")
        if any(char in '{}()#%~\"' + "'" + '=' for char in key):
            # BibTeX keys cannot contain braces/parens or the other
            # structural characters. `ke{y}` otherwise ends the entry
            # at the inner `}`, cataloguing a fieldless entry under a
            # bogus key and silently dropping every real field.
            raise ValueError(f"BibTeX key contains a structural character: {key!r}")
        if any(char.isspace() for char in key):
            # BibTeX keys cannot contain whitespace; cataloguing one
            # creates an entry no citation can ever name (the citation
            # extractor reads the first whitespace-separated token) and
            # no paper page can be scaffolded for.
            raise ValueError(f"BibTeX key contains whitespace: {key!r}")
        if text[i] == closer:
            # A fieldless entry (@misc{key}) ends here; scanning on for a
            # comma would swallow the following entry into a bogus key.
            i += 1
            if not key:
                raise ValueError(f"BibTeX entry with empty key: @{entry_type}{{}}")
            entries.append(BibEntry(key=key, entry_type=entry_type, fields={}))
            continue
        i += 1
        body_start = i
        brace_depth = 0
        in_quote = False
        quote_depth = 0
        while i < len(text):
            char = text[i]
            prev = text[i - 1] if i > 0 else ""
            if in_quote:
                # Braces protect quote characters inside a quoted value
                # ("The {"}quoted{"} word"); only an unbraced, unescaped
                # quote ends it. Escaped braces are literal text.
                if _is_escaped(text, i):
                    pass
                elif char == "{":
                    quote_depth += 1
                elif char == "}" and quote_depth:
                    quote_depth -= 1
                elif char == '"' and not quote_depth:
                    in_quote = False
            elif (char == "@" and brace_depth == 0 and prev in ("", "\n")
                    and re.match(r"@[A-Za-z][A-Za-z0-9_-]*\s*[{(]", text[i:])):
                # A new entry at top level means this entry never closed;
                # scanning on would swallow it into this entry's body.
                raise ValueError(
                    f"Unterminated BibTeX entry: {key or '<missing key>'}")
            elif char == '"' and not _is_escaped(text, i) and brace_depth == 0:
                # Only a top-level quote opens a quoted value; quotes inside
                # a braced value are literal text.
                in_quote = True
                quote_depth = 0
            elif not _is_escaped(text, i):
                # An escaped brace (\{ or \}) is literal text, not structure.
                if char == "{":
                    brace_depth += 1
                elif char == "}":
                    if closer == "}" and brace_depth == 0:
                        break
                    brace_depth = max(0, brace_depth - 1)
                elif char == closer and brace_depth == 0:
                    break
            i += 1
        if i >= len(text):
            # EOF before the closing delimiter: the entry is truncated
            # (and a missing close mid-file swallows the next entry into
            # this body), so cataloguing it would export wrong fields
            # and silently drop the swallowed entry.
            raise ValueError(f"Unterminated BibTeX entry: {key or '<missing key>'}")
        body = text[body_start:i]
        i += 1
        fields = parse_bib_fields(body, macros)
        if not key:
            raise ValueError(f"BibTeX entry with empty key: @{entry_type}{{, ...}}")
        entries.append(BibEntry(key=key, entry_type=entry_type, fields=fields))
    # Callers key entries by BibTeX key, so a duplicate would silently keep
    # only the last. Report every duplicated key at once. BibTeX matches
    # citation keys case-insensitively and reports a repeated entry for
    # keys differing only by case (Smith2020/smith2020), keeping only one,
    # so the comparison folds ASCII case too.
    seen_keys: dict[str, str] = {}
    duplicates: list[str] = []
    for entry in entries:
        folded = entry.key.translate(_ASCII_LOWER)
        first = seen_keys.get(folded)
        if first is not None:
            label = entry.key if first == entry.key else f"{first} / {entry.key}"
            if label not in duplicates:
                duplicates.append(label)
        else:
            seen_keys[folded] = entry.key
    if duplicates:
        raise ValueError(f"Duplicate BibTeX key(s): {', '.join(duplicates)}")
    return entries


def parse_bib_fields(body: str, macros: dict[str, str] | None = None) -> dict[str, str]:
    """Parse the comma-separated field list inside one BibTeX entry."""

    fields: dict[str, str] = {}
    i = 0
    expect_field = True
    while i < len(body):
        while i < len(body) and body[i].isspace():
            i += 1
        if i >= len(body):
            break
        if body[i] == ",":
            # A leading or doubled comma is a syntax error in BibTeX;
            # skipping commas wherever they appeared catalogued it
            # silently. A trailing comma (expect_field at the end of
            # the body) stays valid.
            if expect_field:
                raise ValueError(
                    "BibTeX field list contains a stray comma")
            expect_field = True
            i += 1
            continue
        if not expect_field:
            raise ValueError(
                "BibTeX fields must be comma-separated: "
                f"{body[i:i + 20]!r}")
        expect_field = False

        name_start = i
        while i < len(body) and (body[i].isalnum() or body[i] in "_-"):
            i += 1
        name = body[name_start:i].strip().lower()
        if not name:
            # A character that cannot start a field name (`;`, `!`, ...)
            # is junk in the field list. Stopping here returned the
            # fields parsed so far and silently dropped every following
            # one, cataloguing the entry incomplete.
            raise ValueError(
                f"BibTeX field list contains junk: {body[i:i + 20]!r}")
        if not name[0].isalpha():
            # A field name is a name (title, year, ...); `123 = {x}` is
            # not a field BibTeX would read, so cataloguing it as one
            # exports a field no consumer can use.
            raise ValueError(f"Invalid BibTeX field name: {name!r}")

        while i < len(body) and body[i].isspace():
            i += 1
        if i >= len(body) or body[i] != "=":
            # Skipping to the next comma here swallowed the following
            # well-formed field into the junk token, losing it silently.
            raise ValueError(f"BibTeX field without '=': {name}")
        i += 1
        while i < len(body) and body[i].isspace():
            i += 1

        value, i = parse_bib_value(body, i, macros)
        if name in fields:
            raise ValueError(f"Duplicate BibTeX field: {name}")
        fields[name] = normalize_space(value)
    return fields


# BibTeX predefines the twelve month abbreviations as @string macros.
MONTH_MACROS = {
    "jan": "January", "feb": "February", "mar": "March", "apr": "April",
    "may": "May", "jun": "June", "jul": "July", "aug": "August",
    "sep": "September", "oct": "October", "nov": "November", "dec": "December",
}


def parse_bib_value(
    text: str, start: int, macros: dict[str, str] | None = None
) -> tuple[str, int]:
    """Parse one BibTeX field value starting at ``start``.

    A value may concatenate braced, quoted, or bare parts with ``#``
    (e.g. ``{Foo } # {Bar}`` or ``"Proc. " # suffix``); parts are joined.
    Parsing stops at the comma/newline ending the field, so following
    fields are preserved. A bare part naming a ``@string`` macro expands to
    its definition; braced or quoted text is literal.
    """
    parts: list[str] = []
    i = start
    after_hash = False
    while True:
        while i < len(text) and text[i].isspace():
            i += 1
        if i >= len(text):
            if not parts or after_hash:
                # `title = {C} #` at the end of the entry is a dangling
                # concatenation, not the value "C".
                raise ValueError("BibTeX field with no value")
            break
        char = text[i]
        if char == "{":
            part, i = parse_braced_value(text, i)
        elif char == '"':
            part, i = parse_quoted_value(text, i)
        else:
            part_start = i
            while i < len(text) and text[i] not in ",\n#":
                i += 1
            part = text[part_start:i].strip()
            if part and (any(char.isspace() for char in part) or part[0] in '={}"'):
                # A bare BibTeX value is one token (a number or a @string
                # macro name). `title = hello world` or `title == {A}`
                # is a syntax error there; cataloguing the whole run as
                # a literal title silently exports a value no BibTeX
                # reader would produce.
                raise ValueError(f"BibTeX bare value is not a single token: {part!r}")
            if not part:
                # `title = ,` is not an empty title (that is `title = {}`);
                # it is a syntax error BibTeX rejects.
                raise ValueError("BibTeX field with no value")
            if macros and part.lower() in macros:
                part = macros[part.lower()]
            elif part.lower() in MONTH_MACROS:
                # A user @string of the same name (handled above) wins.
                part = MONTH_MACROS[part.lower()]
            elif (
                macros is not None
                and re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", part)
            ):
                # A bare identifier is a macro reference in BibTeX; an
                # undefined one (typo, or defined only later in the file)
                # is an error there, not a literal venue name.
                raise ValueError(f"Undefined BibTeX @string macro: {part}")
        parts.append(part)
        after_hash = False
        while i < len(text) and text[i].isspace():
            i += 1
        if i < len(text) and text[i] == "#":
            i += 1
            after_hash = True
            continue
        break
    return "".join(parts), i


def parse_braced_value(text: str, start: int) -> tuple[str, int]:
    """Parse a brace-delimited BibTeX value, preserving inner content."""

    depth = 0
    i = start
    chunk_start = start + 1
    while i < len(text):
        char = text[i]
        if i > start and _is_escaped(text, i):
            i += 1
            continue
        if char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                return text[chunk_start:i], i + 1
        i += 1
    return text[start + 1 :].strip(), len(text)


def parse_quoted_value(text: str, start: int) -> tuple[str, int]:
    """Parse a quote-delimited BibTeX value."""

    i = start + 1
    chunk_start = i
    depth = 0
    while i < len(text):
        char = text[i]
        if _is_escaped(text, i):
            pass
        elif char == "{":
            depth += 1
        elif char == "}" and depth:
            depth -= 1
        elif char == '"' and not depth:
            return text[chunk_start:i], i + 1
        i += 1
    return text[start + 1 :].strip(), len(text)


def normalize_space(text: str) -> str:
    r"""Collapse BibTeX whitespace without altering other characters.

    Only ASCII whitespace is BibTeX layout: a non-breaking space
    (U+00A0) or other Unicode space in a title is content, and
    Python's Unicode-aware ``\s`` collapsed it to a plain space.
    """

    return re.sub(r"[ \t\r\n\f\v]+", " ", text).strip(" \t\r\n\f\v")


def ensure_parent_dir(path: Path) -> None:
    """Create the parent directory for ``path`` if needed."""

    path.parent.mkdir(parents=True, exist_ok=True)


def write_json(path: Path, payload: dict[str, object]) -> None:
    """Write deterministic JSON with a trailing newline."""

    ensure_parent_dir(path)
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
