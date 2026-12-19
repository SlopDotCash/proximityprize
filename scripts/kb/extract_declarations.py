#!/usr/bin/env python3
"""Catalog every Lean `def`/`theorem`/`lemma`/etc. across the library.

Scans `ArkLib/**/*.lean` and emits a JSON catalog of every declaration with
its file, line, kind, namespace, short name, fully-qualified name, a brief
signature snippet, and the head of its docstring. The catalog supports
library-wide tooling: search/navigation indexes, duplicate-spotting,
documentation coverage reports, and review context.

Usage::

    uv run --no-project --python 3.12 python ./scripts/kb/extract_declarations.py
    uv run --no-project --python 3.12 python ./scripts/kb/extract_declarations.py \
        --root ArkLib/Data/CodingTheory --out /tmp/ct-decls.json

The output is a JSON document with two top-level keys:

* ``files``  — file → list of declarations (with line, kind, namespace,
  short-name, fully-qualified name, brief signature, docstring head).
* ``stats``  — per-root summary counts.

Parsing strategy: pure regex over source text (standard library only, no
`lake env`). Lean's elaborator would be more accurate but introduces a heavy
dependency. The regex catches the canonical declaration kinds and tracks the
current `namespace`/`section`/`end` stack to attach fully-qualified names.

Caveats:

* Multi-line declarations are recognised by their opening line, with a small
  lookahead for names wrapped onto the next line. The signature snippet is
  truncated to the first line after the name.
* Anonymous instances (``instance : Foo where ...``) are recorded under the
  synthetic name ``_anon_instance_<lineno>``.
* `where`-clauses, `theorem ... :=`, `by`-blocks etc. are not parsed beyond
  what is needed to attribute the declaration to a namespace.
* Lines inside a block comment (`/- ... -/`, including `/-!` module
  docstrings) are skipped, using the shared Lean lexer
  (`scripts/lean_lexer.py`) — the same lexing the CI source gates use — so
  prose that starts with a declaration keyword and whole parked files
  wrapped in a block comment never enter the catalog. A string literal that
  merely contains `/-` does not open a comment.
* Lines inside a multi-line string literal are skipped, using the same
  lexer: declaration-shaped text in a string is data, not a declaration,
  and must not enter the catalog or move the namespace stack.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys

from common import DEFAULT_DECLARATIONS_JSON, DEFAULT_LEAN_ROOTS, REPO_ROOT, write_json

# The shared Lean lexer lives in scripts/, one level above this module; the
# test files use the same path convention.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import lean_lexer  # noqa: E402

import re

DECL_KINDS = (
    "theorem", "lemma", "def", "abbrev", "alias", "structure",
    "inductive", "coinductive", "instance", "class", "class inductive",
    "opaque", "axiom", "initialize", "builtin_initialize", "simproc",
    "syntax", "elab", "macro", "declare_syntax_cat",
)

# Match a declaration opener, optionally preceded by attributes / modifiers.
# A declaration name is one or more components joined by dots. One component
# is a plain identifier (possibly starting with a non-ASCII letter —
# `βHensel_…`, `ι`, `𝒟_𝔖`; Lean identifiers may start with any Unicode
# letter, cf. `scripts/lean_lexer.py` mirroring `isIdFirst`) or a
# guillemet-quoted identifier such as `«public»` / `«𝒟_Σ»` — used when the
# name would otherwise be a keyword. The quotes are source spelling, not
# part of the name (cf. `canonical_name` in `scripts/forbidden_tokens.py`,
# which drops them); `parse_file` records the unquoted form.
# Components are matched individually (cf. `COMP`/`NAME` in
# `scripts/lean_lexer.py` and `_COMP`/`_NAME` in
# `scripts/forbidden_tokens.py`) rather than letting a plain identifier
# swallow dots: otherwise `«foo».bar` would capture only `«foo»` and
# `Foo.«public»` would capture `Foo.` with a literal trailing dot.
_DECL_COMP_RE = r"(?:[A-Za-z_][\w'!?]*|[^\W\d_][\w'!?]*|«[^»]+»)"
DECL_NAME_RE = _DECL_COMP_RE + r"(?:\." + _DECL_COMP_RE + r")*"
# One attribute: the body may contain string/char literals (a `]` inside
# one is text, not the close) and one level of nested brackets, as in
# `@[foo [1, 2]]`. Ending the attribute at the first `]` made the whole
# declaration line match nothing, so the declaration was missing from
# the catalog entirely.
_ATTRIBUTE_RE = (
    r"@\[(?:[^\[\]\"]|\"(?:\\.|[^\"\\])*\"|'(?:\\.|[^'\\])'"
    r"|\[(?:[^\[\]\"]|\"(?:\\.|[^\"\\])*\"|'(?:\\.|[^'\\])')*\])*\]"
)
DECL_RE = re.compile(
    r"""^
        (?P<indent>\s*)
        (?:""" + _ATTRIBUTE_RE + r"""\s*)*
        (?:(?:omit|include|open|set_option|variable)\b.*?\bin\s+
         (?:""" + _ATTRIBUTE_RE + r"""\s*)*)?
        (?:private\s+|public\s+|protected\s+|noncomputable\s+|meta\s+
         |partial\s+|mutual\s+|local\s+|scoped\s+|unsafe\s+|nonrec\s+)*
        (?P<kind>class\s+inductive|theorem|lemma|def|abbrev|alias|structure|inductive
                 |coinductive|instance|class|opaque|axiom|builtin_initialize
                 |initialize|simproc|syntax|elab|macro|declare_syntax_cat)
        (?![A-Za-z0-9_'!?])
        (?:(?:\s+|(?=«))(?P<name>"""
    + DECL_NAME_RE
    + r"""))?
        (?P<tail>.*)$
    """,
    re.VERBOSE,
)
WRAPPED_NAME_RE = re.compile(r"^\s*(?P<name>" + DECL_NAME_RE + r")(?P<tail>.*)$")


# A plain identifier, as one `_DECL_COMP_RE` alternative matches it: used by
# `_unquote_name` to decide whether a quoted component's inner text is
# itself a plain identifier. Same guard shape as `canonical_name` in
# `scripts/forbidden_tokens.py`, but in this module's broader identifier
# model (any Unicode letter, as in #889 — e.g. `𝒟_Σ`, whose `Σ` Lean's
# `isIdRest` excludes), so `«𝒟_Σ»` still records as `𝒟_Σ`.
_PLAIN_IDENT_RE = re.compile(r"(?:[A-Za-z_][\w'!?]*|[^\W\d_][\w'!?]*)")


def _unquote_name(name: str) -> str:
    """Drop redundant guillemets around quoted name components.

    Mirrors `canonical_name` in `scripts/forbidden_tokens.py`: the quotes
    are source spelling for a name that would otherwise be a keyword, not
    part of the name itself. Quoting is per component, so each component is
    unquoted on its own (`«foo».bar` → `foo.bar`, `Foo.«public»` →
    `Foo.public`). A quoted component is only unquoted when its inner text
    is itself a plain identifier in this module's model — `«a.b»` stays
    quoted, so the recorded name cannot be confused with three separate
    components.
    """
    def unquote(comp: str) -> str:
        if (
            comp.startswith("«")
            and comp.endswith("»")
            and len(comp) > 2
            and _PLAIN_IDENT_RE.fullmatch(comp[1:-1])
        ):
            return comp[1:-1]
        return comp

    return ".".join(unquote(comp) for comp in re.findall(_DECL_COMP_RE, name))
WRAPPED_NAME_KINDS = {
    "coinductive",
    "theorem", "lemma", "def", "abbrev", "alias", "structure", "inductive",
    "class", "class inductive", "instance", "opaque", "axiom",
    "initialize", "builtin_initialize", "simproc", "declare_syntax_cat",
}

# Scope names are Lean names like declaration names: a component may be
# guillemet-quoted (`namespace «Foo Bar»`, `namespace Foo.«a.b»`) or start
# with a Unicode letter (`namespace 𝒟`). An ASCII-only pattern silently
# dropped such a scope, so every declaration inside it was catalogued
# under the wrong (empty) namespace.
# The shared lexer removes line and block comments before matching.
_SCOPE_TAIL_RE = r"\s*$"
NAMESPACE_RE = re.compile(
    r"^\s*namespace(?:\s+|(?=«))(" + DECL_NAME_RE + r")" + _SCOPE_TAIL_RE
)
# A section opener may carry attributes and module-system modifiers, as in
# `@[expose] public section`. `private` negates an enclosing public section
# for the whole block (`private section`), so it opens a section too:
# without it the opener was untracked and its `end` popped the namespace.
SECTION_RE = re.compile(
    r"^\s*(?:" + _ATTRIBUTE_RE + r"\s*)*(?:private\s+|public\s+|meta\s+|noncomputable\s+)*"
    r"section(?:(?:\s+|(?=«))(" + DECL_NAME_RE + r"))?" + _SCOPE_TAIL_RE
)
END_RE = re.compile(
    r"^\s*end(?:(?:\s+|(?=«))(" + DECL_NAME_RE + r"))?" + _SCOPE_TAIL_RE
)


def _name_components(name: str) -> list[str]:
    """Components of a Lean name, unquoted like declaration names.

    Splitting on every dot would break a quoted component that contains
    one (`Foo.«a.b»` is two components, not three).
    """
    return [_unquote_name(comp) for comp in re.findall(_DECL_COMP_RE, name)]
# A `mutual` block is closed by a bare `end`, like a section. It carries no
# name, so it is tracked on the scope stack only so its closing `end` pops
# the block instead of the enclosing namespace.
MUTUAL_RE = re.compile(r"^\s*mutual" + _SCOPE_TAIL_RE)
DOCSTRING_OPEN_RE = re.compile(r"^\s*/--")


def _docstring_head(text: str) -> str:
    """Strip Lean doc-comment delimiters and return up to ~600 chars of body.

    Captures more than just the first line so that downstream similarity
    tooling sees the whole "what does this declaration do" description, not
    just the first sentence. Two declarations whose first lines happen to
    match (a common artefact of copy-pasted preambles like "Prover's function
    for processing the next round...") otherwise look identical even when
    their bodies clearly distinguish them; capturing more of the body avoids
    those false matches.
    """
    body = text.strip()
    if body.startswith("/--"):
        body = body[3:]
    if body.endswith("-/"):
        body = body[:-2]
    # Join lines, collapse whitespace, take up to a soft cap.
    joined = " ".join(line.strip() for line in body.splitlines() if line.strip())
    return joined[:600]


def _docstring_close(text: str, depth: int) -> tuple[int, int]:
    """Scan `text` for the `-/` closing a docstring at nesting `depth`.

    Lean block comments nest, so a docstring may contain a nested
    `/- ... -/` whose close does not end the docstring. Returns
    (index of the closing `-/`, 0), or (-1, depth at end of text).
    """
    i = 0
    while i < len(text) - 1:
        pair = text[i : i + 2]
        if pair == "/-":
            depth += 1
            i += 2
            # Lean consumes the doc marker only at the outermost opener.
            # At nested depth /--/ is an empty block comment.
            if depth == 1 and i < len(text) and text[i] in "-!":
                i += 1
        elif pair == "-/":
            depth -= 1
            if depth == 0:
                return i, 0
            i += 2
        else:
            i += 1
    return -1, depth


def parse_file(path: Path) -> list[dict]:
    """Return a list of declaration records for one Lean file.

    Maintains a single stack of (kind, name) entries where `kind` is
    ``"ns"`` (`namespace Foo`), ``"section"`` (`section` or
    `section Foo`), or ``"mutual"`` (a `mutual` block, tracked only so
    its closing `end` pops the block rather than the enclosing
    namespace). The *current namespace* is the dot-concatenation
    of the `"ns"` entries. A bare `end` pops the top of the stack
    (whichever kind it is); `end Foo` pops back through the matching
    `"ns"` entry. Lean tolerates `end Foo` closing a section labelled
    `Foo` too — we treat that identically to popping the most recent
    matching label.

    Lines inside a block comment (`/- ... -/`, including `/-!` module
    docstrings) are skipped via the shared Lean lexer's comment mask, so
    comment prose and whole parked files wrapped in a block comment never
    contribute declarations or stack entries. Docstring (`/--`) spans are
    tracked separately, as before, so a declaration keeps its docstring head.
    """
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()
    stack: list[tuple[str, str]] = []
    decls: list[dict] = []
    pending_doc: str = ""
    attr_depth = 0
    in_doc = False
    doc_depth = 0
    doc_buf: list[str] = []
    # One reading from the shared Lean lexer (the same lexing the CI source
    # gates use). The comment mask is 1 where a character sits inside a
    # comment or docstring; the top-level literal spans mark string data, so
    # a line that starts inside one cannot start a declaration.
    # Line start offsets come from `splitlines(keepends=True)` so they stay
    # aligned with `lines` whatever line terminators the file uses.
    reading = lean_lexer.lex(text)
    comment = reading.comment_mask()
    literal_spans = reading.strings
    quoted_brackets = {
        i for start, end in reading.quoted for i in range(start, end)
        if text[i] in "[]"
    }
    line_starts: list[int] = []
    offset = 0
    for chunk in text.splitlines(keepends=True):
        line_starts.append(offset)
        offset += len(chunk)

    def current_namespace() -> str:
        return ".".join(name for kind, name in stack if kind == "ns")

    def uncommented(line: str, start: int) -> str:
        """Keep token boundaries and quoted names intact through nested comments."""
        return "".join(
            " " if comment[start + offset] else char
            for offset, char in enumerate(line)
        )

    def wrapped_decl_name(line_index: int, kind: str) -> tuple[str, str] | None:
        """Return a declaration name wrapped onto the next source line, if any."""
        if kind not in WRAPPED_NAME_KINDS or line_index >= len(lines):
            return None
        # Consult the same lexer as the outer declaration loop, including
        # nested and multiline comments closing just before the name.
        while line_index < len(lines):
            raw_next = uncommented(lines[line_index], line_starts[line_index])
            if raw_next.strip():
                break
            line_index += 1
        else:
            return None
        # The wrapped name may sit at column 0 (`theorem\nfoo : ...` is
        # valid Lean); requiring indentation catalogued it as anonymous.
        # The header-starter checks below, plus the keyword guard, keep a
        # following command from being swallowed as the name.
        stripped = raw_next.strip()
        if not stripped or stripped.startswith(("--", "/-", "@[", ":=", "where")):
            return None
        m_name = WRAPPED_NAME_RE.match(raw_next)
        if not m_name:
            return None
        name = m_name.group("name")
        if name in DECL_KINDS or name in {
            "namespace", "section", "end", "mutual", "private", "protected",
            "public", "noncomputable", "meta", "partial", "local", "scoped",
            "unsafe", "nonrec",
        }:
            return None
        tail = m_name.group("tail").strip()
        # What may follow a declaration name in its header: binders, a
        # type ascription or definition, `where`, a structure/class
        # `extends` clause, an inductive's constructors (`| mk`), or a
        # universe binder (`foo.{u}`). Accepting only the first group
        # catalogued a wrapped `structure\nFoo extends Bar` (and its
        # kin) as anonymous.
        header_start = re.compile(
            r"(?:[(\[{:\u2983]|:=|\|\s|\.\{|(?:where|extends|deriving)\b)"
        )
        if tail:
            if not header_start.match(tail):
                return None
        elif line_index + 1 >= len(lines):
            return None
        else:
            after_name = lines[line_index + 1].strip()
            if not header_start.match(after_name):
                return None
        return name, tail

    def wrapped_scope_name(line_index: int) -> str | None:
        while line_index < len(lines):
            candidate = uncommented(lines[line_index], line_starts[line_index])
            if candidate.strip():
                break
            line_index += 1
        else:
            return None
        match = re.fullmatch(r"\s*(" + DECL_NAME_RE + r")\s*", candidate)
        if match is None or match.group(1) in DECL_KINDS or match.group(1) in {
            "namespace", "section", "end", "mutual", "private", "protected",
            "public", "noncomputable", "meta", "partial", "local", "scoped",
            "unsafe", "nonrec",
        }:
            return None
        return match.group(1)

    def code_after_comment(raw: str, abs_start: int) -> str | None:
        """Remainder of this line after a leading comment, if any.

        `/- note -/ def foo := 1` is a declaration, and a multi-line
        comment closing as `-/ def foo` likewise; the comment mask marks
        exactly where the comment ends (nesting included). Stops at the
        next comment/docstring segment too (`/- note -/ /-- doc -/ def`),
        so the caller can process that segment instead of skipping it.
        """
        in_gap = False
        for offset, char in enumerate(raw):
            masked = comment[abs_start + offset] == 1
            if not masked:
                if not char.isspace():
                    return raw[offset:]
                in_gap = True
            elif in_gap:
                return raw[offset:]
        return None

    span_index = 0
    for idx, raw in enumerate(lines, start=1):
        line_start = line_starts[idx - 1]
        # A line that starts inside a multi-line string literal is string
        # data: not a command, declaration, or docstring.
        while span_index < len(literal_spans) and literal_spans[span_index][1] <= line_start:
            span_index += 1
        if span_index < len(literal_spans):
            start, end = literal_spans[span_index]
            if start < line_start < end:
                continue
        # Whether this line starts inside a block comment opened on an
        # earlier line (the line terminator ending the previous line is
        # masked as comment exactly then), and whether its first
        # non-whitespace character sits inside a comment. The lexer's mask
        # handles nesting and ignores `/-` inside string literals.
        started_in_comment = line_start > 0 and comment[line_start - 1] == 1
        abs_start = line_start
        # Strip leading comment/docstring segments until live code (or
        # nothing) remains: a declaration may share the line a docstring
        # or block comment closes on (`/-- doc -/ def foo`,
        # `/- note -/ def foo`, `-/ def foo` are all valid Lean), and
        # segments may chain (`/- note -/ /-- doc -/ def foo`).
        skip_line = False
        while True:
            if not raw.strip():
                skip_line = True
                break
            first_non_ws = abs_start + (len(raw) - len(raw.lstrip()))
            in_comment = comment[first_non_ws] == 1
            if in_doc:
                close, doc_depth = _docstring_close(raw, doc_depth)
                if close == -1:
                    doc_buf.append(raw)
                    skip_line = True
                    break
                doc_buf.append(raw[: close + 2])
                pending_doc = "\n".join(doc_buf)
                doc_buf = []
                in_doc = False
                raw = raw[close + 2:]
                abs_start += close + 2
                started_in_comment = False
                continue
            if not started_in_comment and DOCSTRING_OPEN_RE.match(raw):
                close, doc_depth = _docstring_close(raw, 0)
                if close == -1:
                    doc_buf = [raw]
                    in_doc = True
                    skip_line = True
                    break
                pending_doc = raw[: close + 2]
                raw = raw[close + 2:]
                abs_start += close + 2
                continue
            if started_in_comment or in_comment:
                # Prose inside a block comment (including a /-- opener
                # nested in one) is not code, but what follows the
                # comment's close on this line is.
                suffix = code_after_comment(raw, abs_start)
                if suffix is None:
                    skip_line = True
                    break
                abs_start += len(raw) - len(suffix)
                raw = suffix
                started_in_comment = False
                continue
            break
        if skip_line:
            continue

        # Skip attribute bodies before looking for commands. A closing
        # bracket can share a line with the declaration. Brackets in
        # strings, quoted names and comments cannot close an attribute.
        while attr_depth or raw.lstrip().startswith("@["):
            for bracket in re.finditer(r"[\[\]]", raw):
                pos = abs_start + bracket.start()
                if reading.kind[pos] != lean_lexer.CODE or pos in quoted_brackets:
                    continue
                attr_depth += 1 if bracket.group() == "[" else -1
                if attr_depth == 0:
                    raw = raw[bracket.end():]
                    abs_start += bracket.end()
                    break
            else:
                raw = ""
                break
        if not raw.strip() or raw.lstrip().startswith("--"):
            continue

        # Track namespace / section / end.
        scope = uncommented(raw, abs_start) if "/-" in raw or "--" in raw else raw
        m_ns = NAMESPACE_RE.match(scope)
        if m_ns is None and re.fullmatch(r"\s*namespace\s*", scope):
            wrapped = wrapped_scope_name(idx)
            if wrapped is not None:
                m_ns = NAMESPACE_RE.match(scope.rstrip() + " " + wrapped)
        if m_ns:
            # A compound namespace opens nested scopes: `namespace Foo.Bar`
            # can be closed by `end Bar` (leaving Foo) or by `end Foo.Bar`.
            parts = _name_components(m_ns.group(1))
            if parts[:1] == ["_root_"] and not any(
                kind == "ns" for kind, _name in stack
            ):
                # At the top level `namespace _root_.Foo` opens `Foo`:
                # `_root_` is the root marker, not a namespace component
                # (inside another namespace it stays a literal component).
                parts = parts[1:]
            stack.extend(("ns", part) for part in parts)
            pending_doc = ""
            continue
        m_sec = SECTION_RE.match(scope)
        if m_sec:
            label = m_sec.group(1)
            if label is None:
                label = wrapped_scope_name(idx)
            # Each component of a dotted section opens a scope. A dot
            # inside a quoted component stays part of that component.
            parts = _name_components(label) if label else [""]
            stack.extend(("section", part) for part in parts)
            pending_doc = ""
            continue
        m_mut = MUTUAL_RE.match(scope)
        if m_mut:
            stack.append(("mutual", ""))
            pending_doc = ""
            continue
        m_end = END_RE.match(scope)
        if m_end:
            label = m_end.group(1)
            if label is None:
                label = wrapped_scope_name(idx)
            if label:
                # Pop entries until we drop the scope(s) named by `label`,
                # regardless of kind. (Lean is permissive: `end Foo` will
                # close a section labelled `Foo` or a namespace `Foo`, and
                # `end Foo.Bar` closes both nested namespace scopes.)
                parts = _name_components(label)
                while stack:
                    top = [name for _kind, name in stack[-len(parts):]]
                    if top == parts:
                        del stack[-len(parts):]
                        break
                    stack.pop()
            elif stack:
                stack.pop()
            pending_doc = ""
            continue

        # Match the declaration against the comment-blanked line, like the
        # scope commands above: a block comment between header tokens
        # (`def /- note -/ foo`, `private /-x-/ def foo`) is trivia to
        # Lean, but against the raw line the name group failed (the
        # declaration catalogued as anonymous) or the whole match failed
        # (the declaration was missing). Blanking preserves offsets and
        # keeps string and quoted-name text intact.
        m_decl = DECL_RE.match(scope)
        if m_decl:
            kind = " ".join(m_decl.group("kind").split())
            name = m_decl.group("name")
            tail = m_decl.group("tail").strip()
            if kind in {"initialize", "builtin_initialize"} and name is not None \
                    and not tail.startswith(":"):
                pending_doc = ""
                continue
            if kind == "simproc" and name is not None \
                    and not tail.startswith(("(", ":=")):
                pending_doc = ""
                continue
            tail_for_sig: str | None = None
            if kind in {"syntax", "elab", "macro"}:
                named = re.match(
                    r"\(\s*name\s*:=\s*(" + DECL_NAME_RE + r")\s*\)", tail)
                if named is None:
                    pending_doc = ""
                    continue
                name = named.group(1)
            # `alias ⟨foo, bar⟩ := foo_bar_iff` creates both `foo` and
            # `bar` (a `_` direction creates nothing); the name group
            # cannot match the `⟨`, so the command was catalogued as one
            # anonymous alias and neither created declaration was in the
            # catalog (`alias ⟨_, funext_heq⟩ := funext_heq_iff` in
            # ArkLib/Data/Fin/Basic.lean). Record each named direction.
            alias_names: list[str] = []
            if kind == "alias" and name is None and tail.startswith("⟨"):
                # A quoted direction may itself contain a comma or the
                # closing angle's lookalike: in `alias ⟨«a,b», bar⟩` the
                # first `»` closes `«a,b»`, not the angle group, and the
                # comma inside the quotes is not a direction separator.
                # Scanning naively catalogued a fabricated `b` and dropped
                # both real declarations. Split only outside `«…»`.
                parts: list[str] = []
                current: list[str] = []
                index = 1
                closed = False
                while index < len(tail):
                    char = tail[index]
                    if char == "«":
                        close_quote = tail.find("»", index + 1)
                        if close_quote == -1:
                            break
                        current.append(tail[index:close_quote + 1])
                        index = close_quote + 1
                        continue
                    if char == "⟩":
                        closed = True
                        break
                    if char == ",":
                        parts.append("".join(current))
                        current = []
                    else:
                        current.append(char)
                    index += 1
                if closed:
                    parts.append("".join(current))
                    alias_names = [
                        _unquote_name(part.strip())
                        for part in parts
                        if part.strip() not in ("", "_")
                        and re.fullmatch(DECL_NAME_RE, part.strip())
                    ]
            if name is None and kind == "instance" and (
                tail == "(" or re.match(r"\(\s*priority\b", tail)
            ):
                # `instance (priority := 100) myInst : Foo` names the
                # instance after the priority clause; recording it as
                # anonymous loses the name every reference uses.
                # The priority expression may itself nest parentheses
                # (`(priority := (100))`, `(priority := 100 + (2))`); a
                # `[^)]*` scan stops at the inner `)` and the instance is
                # then recorded as anonymous. Walk to the matching close.
                # Whitespace may follow the opening paren
                # (`( priority := 100 )`) and the clause may wrap
                # across lines. Scan each line once until the parens balance.
                clause = tail
                clause_line = idx
                depth = 0
                close = -1
                while True:
                    for pos, char in enumerate(clause.partition("--")[0]):
                        if char == "(":
                            depth += 1
                        elif char == ")":
                            depth -= 1
                            if depth == 0:
                                close = pos
                                break
                    if close != -1 or clause_line >= len(lines):
                        break
                    following = lines[clause_line]
                    if not following.strip():
                        break
                    clause = following
                    clause_line += 1
                m_prio = (
                    re.match(r"\s*(" + DECL_NAME_RE + r")", clause[close + 1:])
                    if close != -1
                    else None
                )
                if m_prio:
                    name = _unquote_name(m_prio.group(1))
                    rest = clause[close + 1 + m_prio.end():].strip()
                    tail_for_sig = (name + " " + rest).strip()
                elif close != -1 and (
                    not clause[close + 1:].strip()
                    or clause[close + 1:].strip().startswith("--")
                ):
                    # The name may wrap to the next line after the priority
                    # clause alone on this one (a trailing comment after
                    # the clause does not end the declaration header).
                    wrapped = wrapped_decl_name(clause_line, kind)
                    if wrapped is not None:
                        name, wrapped_tail = wrapped
                        name = _unquote_name(name)
                        tail_for_sig = (name + " " + wrapped_tail).strip()
            if alias_names:
                name = alias_names[0]
                tail_for_sig = tail
            elif name is None:
                wrapped = (
                    wrapped_decl_name(idx, kind)
                    if not tail or tail.startswith("--")
                    else None
                )
                if wrapped is None:
                    name = f"_anon_{kind}_{idx}"
                    # The record prepends the kind; using the whole raw
                    # line here duplicated it (`instance instance : ...`).
                    tail_for_sig = tail
                else:
                    name, wrapped_tail = wrapped
                    name = _unquote_name(name)
                    tail_for_sig = (name + " " + wrapped_tail).strip()
            elif tail_for_sig is None:
                name = _unquote_name(name)
                tail_for_sig = (name + " " + tail).strip()
            base_namespace = current_namespace()
            for record_name in alias_names or [name]:
                namespace = base_namespace
                if record_name.startswith("_root_."):
                    # A `_root_`-prefixed declaration name escapes the
                    # enclosing namespace in Lean (`def _root_.Baz.qux`
                    # inside `namespace Foo` declares Baz.qux, not
                    # Foo._root_.Baz.qux).
                    full_name = record_name[len("_root_."):]
                    components = _name_components(full_name)
                    namespace = ".".join(components[:-1])
                else:
                    full_name = (f"{namespace}.{record_name}"
                                 if namespace else record_name)
                    components = (_name_components(record_name)
                                  if "." in record_name else [record_name])
                # Dedup uses the last component. A quoted identifier such
                # as «a.b» stays whole in both ordinary and
                # root-qualified names.
                decls.append({
                    "short_name": components[-1] if components else record_name,
                    "name": full_name,
                    "kind": kind,
                    "namespace": namespace,
                    "line": idx,
                    "signature": (kind + " " + tail_for_sig)[:200],
                    "doc": _docstring_head(pending_doc),
                })
            pending_doc = ""
        elif raw.strip() and not raw.lstrip().startswith("--"):
            # Non-blank, non-comment line that's not a decl drops pending doc.
            # (Real-world: a doc-comment immediately preceding the decl pairs;
            # intervening blank lines are OK, but other content breaks the link.)
            if not raw.lstrip().startswith(
                    ("open ", "set_option", "variable", "include ", "omit ")) \
                    and not re.fullmatch(
                        r"\s*(?:private|public|protected|noncomputable|meta|"
                        r"partial|local|scoped|unsafe|nonrec)"
                        r"(?:\s+(?:private|public|protected|noncomputable|meta|"
                        r"partial|local|scoped|unsafe|nonrec))*\s*",
                        scope):
                pending_doc = ""

    return decls


def lean_files_under(root: Path) -> list[Path]:
    """Return tracked Lean files under ``root``.

    Generated KB artifacts must describe the committed library, not local
    scratch files that happen to exist in an agent checkout.
    """

    # Resolve first: a root spelled through `..` segments (as
    # `--root ../<repo>/ArkLib/...` produces) is lexically "inside" the
    # repo, so git ls-files was handed a `../` pathspec and crashed.
    root = root.resolve()
    try:
        root_rel = root.relative_to(REPO_ROOT)
    except ValueError:
        # A single .lean file outside the repo is a root too; rglob on a
        # file yields nothing, silently producing an empty catalog.
        if root.is_file():
            return [root] if root.suffix == ".lean" else []
        return sorted(path for path in root.rglob("*.lean") if path.is_file())

    result = subprocess.run(
        ["git", "ls-files", "-z", "--", root_rel.as_posix()],
        cwd=REPO_ROOT,
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    return [
        REPO_ROOT / rel
        for rel in result.stdout.decode("utf-8", errors="replace").split("\0")
        if rel.endswith(".lean")
    ]


def _display_path(path: Path) -> str:
    """Repo-relative display path, or the path itself outside the repo.

    ``lean_files_under`` already supports roots outside ``REPO_ROOT`` (it
    falls back to ``rglob``); labelling their files must not crash there.
    Callers resolve the root once. Resolving each source would collapse
    different module filenames that point at the same file.
    """
    try:
        return path.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return path.as_posix()


def extract_declarations(roots: list[Path], *, require_nonempty: bool = False) -> dict[str, object]:
    """Scan ``roots`` and build the file → declarations catalog with stats."""

    files: dict[str, dict] = {}
    stats: dict[str, dict] = {}
    for root in dict.fromkeys(path.resolve() for path in roots):
        # Overlapping roots (e.g. ArkLib and ArkLib/Research, or the same
        # root twice) reach the same file again: the catalog holds it
        # once, so stats must count it once too -- otherwise the summed
        # totals in main()/the dedup report exceed the catalog. A root's
        # stats therefore count the files first catalogued under it.
        root_stats = stats.setdefault(
            _display_path(root), {"files": 0, "declarations": 0}
        )
        paths = lean_files_under(root)
        if require_nonempty and not paths:
            raise ValueError(f"Root with no Lean files: {root}")
        for path in paths:
            rel = _display_path(path)
            if rel in files:
                continue
            decls = parse_file(path)
            files[rel] = {"declarations": decls}
            root_stats["files"] += 1
            root_stats["declarations"] += len(decls)
    return {"files": files, "stats": stats}


def parse_args() -> argparse.Namespace:
    """Parse CLI arguments."""

    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument(
        "--root", nargs="+", type=Path, default=DEFAULT_LEAN_ROOTS,
        help="One or more directories to scan (default: the unified ArkLib tree, including research and tests).",
    )
    parser.add_argument(
        "--out", type=Path, default=DEFAULT_DECLARATIONS_JSON,
        help="Output JSON path (default: docs/kb/_generated/declarations.json).",
    )
    return parser.parse_args()


def main() -> int:
    """Entry point."""

    args = parse_args()
    roots = [r if r.is_absolute() else REPO_ROOT / r for r in args.root]
    missing = [r for r in roots if not r.exists()]
    if missing:
        raise SystemExit(f"Missing roots: {missing}")
    if args.out.is_symlink():
        raise SystemExit(f"Refusing linked catalog output: {args.out}")
    try:
        output_path = args.out.resolve()
    except (RuntimeError, OSError) as error:
        raise SystemExit(f"Cannot check catalog path {args.out}: {error}") from error
    if output_path.suffix.casefold() == ".lean" or (
        output_path.is_file() and output_path.stat().st_nlink > 1
    ):
        # The catalog is built from the Lean tree; writing it over a
        # source file destroys that input, and a not-yet-existing
        # `*.lean` output would be scanned as a source on the next run.
        raise SystemExit(
            f"Refusing to overwrite Lean source or linked file with catalog: {output_path}")
    if output_path.exists() and not output_path.is_file():
        raise SystemExit(
            f"Refusing non-regular catalog output: {output_path}")
    try:
        payload = extract_declarations(roots, require_nonempty=True)
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"Cannot read declaration catalog inputs: {error}") from error
    try:
        write_json(output_path, payload)
    except OSError as error:
        raise SystemExit(
            f"Cannot write catalog to {output_path}: {error}") from error
    total = sum(s["declarations"] for s in payload["stats"].values())
    file_count = sum(s["files"] for s in payload["stats"].values())
    print(
        f"Wrote declaration catalog with {total} declarations across "
        f"{file_count} files to {args.out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
