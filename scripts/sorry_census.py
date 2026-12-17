#!/usr/bin/env python3
"""Deterministic sorry/admit census for the library and research source trees.

Produces a per-declaration inventory of every `sorry`/`admit` token under
ArkLib/ (including research and extensions, excluding ArkLib/Tests/), distinguishing
real proof holes from docstring/comment mentions.
With --fail-on-holes (the CI gate), exits non-zero if any live hole exists.

Usage:
  python3 scripts/sorry_census.py                  # report summary
  python3 scripts/sorry_census.py --fail-on-holes  # CI gate: 0 live holes
  python3 scripts/sorry_census.py --out census.json

A token is classified as:
  hole — `sorry`/`admit`/`sorryAx` in live code (a tactic body or term position),
         including code spliced into an interpolated string (`s!"{sorry}"`)
         or inside a `{...}` splice of ANY non-raw `"..."` string (see below),
         or a live use of the core API that builds `sorryAx` (`mkSorry`, ...).
         `sorryAx` is the kernel axiom both `sorry` and `admit` elaborate to
         (Lean `Init/Prelude.lean`); writing it directly is a hole and must not
         slip past the `sorry` word-boundary match. A plain `sorry`/`admit`
         keyword inside a `«...»` quoted identifier is a name, not a hole:
         `def «sorry» : Nat := 1` and `def x : Nat := «sorry»` introduce or
         reference a declaration named `sorry` and elaborate no axiom; the
         same holds for a qualified or field reference (`Foo.sorry`,
         `s.sorry`) and a name literal (`` `sorry ``). Quoting
         does not exempt the kernel axiom or the sorry-building API: in Lean 4
         `«sorryAx»` is the same identifier as `sorryAx` (and likewise
         `«mkSorry»`, `«admitGoal»`, qualified forms such as
         `«Lean.Elab.Term.mkSorry»`), so those still count as holes.
         `exact?` / `apply?` with the library-search `all` option left on
         (`+all`, `(all := true)`, `(config := { all := true })`, and the
         same after a later override) are holes too: on Lean v4.30.0-rc2
         `Lean.Elab.LibrarySearch.exact?` calls `admitGoal` on that path
         even when a complete proof was found, and the declaration still
         elaborates. A computed or inherited value for `all` is treated
         conservatively unless a later item turns it off. Use `-all` or
         `(all := .false)` to explicitly select the non-collecting mode.
         `apply?` in tactic position can also admit an incomplete suggestion
         with `all` disabled. Use an explicit proof or a closing `exact?` in
         place of `apply?`. The source scan recognizes ordinary tactic entry
         forms and is not a parser for user-defined tactic syntax.
  doc  — inside a docstring `/-- ... -/`, block comment `/- ... -/`,
         line comment `-- ...`, raw-string literal, char literal, or the
         literal (non-splice) text of a string (includes prose words
         containing 'admit')

Lexing is shared with scripts/forbidden_tokens.py and
scripts/check-research-boundary.py (scripts/lean_lexer.py): comments (a doc
comment's body starts after `/--`), string/raw-string/char literals,
interpolation holes, quoted identifiers, identifiers and numbers are lexed
together with Lean's identifier characters.

Why every splice counts: many Lean 4.30 built-ins parse a bare string with
`interpolatedStr(term)` and no `!` prefix (`dbg_trace "{x}"`, `throwError`,
`throwErrorAt`, `throwNamedError[At]`, `logNamedError[At]`,
`logNamedWarning[At]`, `trace[cls]`, `trace_goal[cls]`, `Macro.trace[cls]`),
and any project `syntax ... interpolatedStr(term)` can add more. Tracking
consumers is fragile, so a token counts as a hole when it is code in ANY
reading: a literal whose plain and interpolated readings end at the same
offset counts its `{...}` contents as code, and for a literal whose readings
end at different offsets every combination of readings is lexed (the rest of
the file depends on the choice). A plain string like `"{sorry}"` is therefore
a (rare, harmless) false positive. If a file has more combinations than the
lexer's budget, every token in it counts as a hole (fail closed).
The containing declaration is the nearest preceding `theorem|lemma|def|
instance|example|abbrev|opaque|structure|class|class inductive|inductive|
coinductive|axiom` header.

Lake builds check the core `stop` tactic separately with StopTacticPlugin,
using parsed Lean syntax to distinguish the tactic from ordinary names.

This is a lexical census, not an elaborated audit: the post-build axiom audit
(scripts/axiom_audit.py) is what reports `sorryAx` in a pinned declaration.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
import re

import lean_lexer

# `example`/`instance` may be anonymous (`example : True := sorry`), and a
# declaration name may wrap to the line after its keyword; requiring a
# same-line name attributed those holes to the previous declaration.
DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:public\s+|private\s+|protected\s+|noncomputable\s+|partial\s+|scoped\s+|unsafe\s+|nonrec\s+|meta\s+|local\s+)*"
    r"(?:(theorem|lemma|def|abbrev|opaque|structure|class\s+inductive|class|inductive|coinductive|axiom)\s+([^\s({\[:]+)"
    r"|(example|instance)" + lean_lexer.ID_END + ")",
    re.MULTILINE,
)
# Lean identifiers may continue with `'`/`!`/`?` and friends (ID_REST), so
# `sorry'` is a different name, not a hole; a trailing `\b` would match inside
# it. The leading `\b` stays, so qualified or quoted `sorryAx` still counts.
TOKEN_RE = re.compile(r"\b(sorry|admit|sorryAx)" + lean_lexer.ID_END)
# Keywords that a `«...»` quote turns into an ordinary identifier. Every other
# hole target (`sorryAx`, the SORRY_API_RE names) is already an identifier, so
# quoting it changes nothing and it stays a hole.
QUOTABLE_KEYWORDS = frozenset({"sorry", "admit"})
# A metaprogram can close a goal with `sorryAx` through the core API without a
# `sorry` token, e.g. `elab "t" : tactic => do (← getMainGoal).assign (← mkSorry ..)`.
# (`sorryAx` itself is already in TOKEN_RE.)
SORRY_API_RE = re.compile(
    r"\b(mkSorry|mkLabeledSorry|mkSyntheticSorry\w*|admitGoal|elabSorry|evalSorry)"
    + lean_lexer.ID_END
)
# `exact?` / `apply?` are tactics, not identifiers, but `?` is an identifier
# character, so the match is bounded the same way Lean lexes a name.
_LIBSEARCH_RE = re.compile(r"exact\?|apply\?")
# Same identifier classes as scripts/forbidden_tokens.py (Lean v4.30 isIdRest).
_LETTER_LIKE = (
    "\u03b1-\u03ba\u03bc-\u03c9"
    "\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9"
    "\u03ca-\u03fb"
    "\u1f00-\u1ffe"
    "\u2100-\u214f"
    "\U0001d49c-\U0001d59f"
    "\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u00ff"
    "\u0100-\u017f"
)
_SUBSCRIPT_ALNUM = "\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
_ID_FIRST_RE = re.compile("[" + "A-Za-z_" + _LETTER_LIKE + "]")
_ID_REST_RE = re.compile("[" + "A-Za-z0-9_'!?" + _LETTER_LIKE + _SUBSCRIPT_ALNUM + "]")
_OPEN_BRACKETS = {"(": ")", "{": "}", "[": "]", "⟨": "⟩"}
_CLOSE_BRACKETS = {close: open_ for open_, close in _OPEN_BRACKETS.items()}


_INVERT = bytes.maketrans(b"\x00\x01", b"\x01\x00")


def strip_comments_map(text: str) -> bytes:
    """Per-character mask: 1 if the character is code in NO reading of the file.

    Lean v4.30.0-rc2 has many `interpolatedStr(term)` consumers without a `!`
    prefix (`dbg_trace`, `throwError[At]`, `throwNamedError[At]`,
    `logNamedError[At]`, `logNamedWarning[At]`, `trace[..]`, `trace_goal[..]`,
    `Macro.trace[..]`), and projects can declare more, so a bare `"..."` may or
    may not be interpolated. Rather than guess, `lean_lexer.explore` lexes
    every combination of readings of the file's ambiguous literals, and the
    `{...}` contents of the other literals count as code. A character is masked
    only if it is a comment or literal text in every reading, so a `sorry` live
    under any reading is a hole (checking only the all-plain and the
    all-interpolated readings missed a `sorry` that is live only in a mixed
    one). The cost is a rare false positive such as a plain `"{sorry}"`
    string. Past the exploration budget nothing is masked (fail closed).
    """
    readings, exhausted = lean_lexer.explore(text)
    if exhausted:
        return bytes(len(text))
    return lean_lexer.live_mask(readings).translate(_INVERT)


def _skip_ws(text: str, mask: list[bool], i: int, end: int) -> int:
    # The mask includes strings, which are terms and cannot be skipped as trivia.
    while i < end:
        if text[i].isspace():
            i += 1
        elif mask[i] and text.startswith("--", i):
            newline = text.find("\n", i + 2, end)
            i = end if newline < 0 else newline
        elif mask[i] and text.startswith("/-", i):
            depth = 1
            i += 2
            while i < end and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        else:
            break
    return i


def _read_ident(text: str, i: int, end: int) -> tuple[str | None, int]:
    if i >= end:
        return None, i
    if text[i] == "«":
        close = text.find("»", i + 1, end)
        return (text[i + 1:close], close + 1) if close >= 0 else (None, i)
    if not _ID_FIRST_RE.fullmatch(text[i]):
        return None, i
    j = i + 1
    while j < end and _ID_REST_RE.fullmatch(text[j]):
        j += 1
    return text[i:j], j


def _quoted_spans(text: str, mask: list[bool]) -> list[tuple[int, int]]:
    """Live `«...»` names. Their interior is not a tactic, and `)` inside one is not syntax."""
    spans: list[tuple[int, int]] = []
    i, n = 0, len(text)
    while i < n:
        if text[i] == "«" and not mask[i]:
            j = text.find("»", i + 1)
            if j < 0:
                break
            spans.append((i, j + 1))
            i = j + 1
        else:
            i += 1
    return spans


def _in_span(i: int, spans: list[tuple[int, int]]) -> bool:
    return any(a <= i < b for a, b in spans)


def _match_bracket(text: str, mask: list[bool], open_i: int, end: int) -> int | None:
    """Index of the bracket closing `text[open_i]`, ignoring comments and `«...»`."""
    close_for = _OPEN_BRACKETS.get(text[open_i])
    if close_for is None:
        return None
    depth = 0
    i = open_i
    while i < end:
        if mask[i]:
            i += 1
            continue
        if text[i] == "«":
            j = text.find("»", i + 1, end)
            if j < 0:
                return None
            i = j + 1
            continue
        ch = text[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth -= 1
            if depth == 0 and ch == close_for:
                return i
            if depth < 0:
                return None
        i += 1
    return None


_DECL_NAME = re.compile(lean_lexer.NAME)


def _optional_decl_name(text: str, mask: bytes, start: int, kind: str) -> str | None:
    """Find an optional name past an instance's priority annotation and comments."""
    end = len(text)
    i = _skip_ws(text, mask, start, end)
    if kind == "instance" and text.startswith("(", i):
        key, j = _read_ident(text, _skip_ws(text, mask, i + 1, end), end)
        if key != "priority" or not text.startswith(":=", _skip_ws(text, mask, j, end)):
            return None  # a binder of an anonymous instance
        close = _match_bracket(text, mask, i, end)
        if close is None:
            return None
        i = _skip_ws(text, mask, close + 1, end)
    match = _DECL_NAME.match(text, i)
    return match.group() if match else None


def _term_end(text: str, mask: list[bool], i: int, end: int) -> int:
    """End of a config term: a top-level comma, or `end`."""
    depth = 0
    while i < end:
        if mask[i]:
            i += 1
            continue
        if text[i] == "«":
            j = text.find("»", i + 1, end)
            if j < 0:
                return end
            i = j + 1
            continue
        ch = text[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS and depth:
            depth -= 1
        elif ch == "," and depth == 0:
            return i
        i += 1
    return end


_BOOL_ATOMS = tuple(
    prefix + name for prefix in ("", ".", "Bool.", "_root_.Bool.") for name in ("false", "true")
)
_EXPLICIT_FALSE = {".false", "_root_.Bool.false"}


def _paren_contents(
    text: str, mask: list[bool], start: int, end: int
) -> tuple[int, int]:
    i = _skip_ws(text, mask, start, end)
    while i < end and text[i] == "(":
        close = _match_bracket(text, mask, i, end)
        if close is None or _skip_ws(text, mask, close + 1, end) != end:
            break
        end = close
        i = _skip_ws(text, mask, i + 1, end)
    return i, end


def _bool_atom(text: str, mask: list[bool], start: int, end: int) -> str | None:
    i, end = _paren_contents(text, mask, start, end)
    for atom in _BOOL_ATOMS:
        if text.startswith(atom, i, end) and _skip_ws(text, mask, i + len(atom), end) == end:
            return atom
    return None


def _config_has_all_off(text: str, mask: list[bool], start: int, end: int) -> bool:
    """Recognize simple structure literals with a definitely disabled `all`.

    Inherited/computed configurations need an explicit later override. Other
    fields in a recognized literal must have simple values so a newline
    introducing another field cannot be mistaken for part of their value.
    """
    i, end = _paren_contents(text, mask, start, end)
    if i >= end or text[i] != "{":
        return False
    close = _match_bracket(text, mask, i, end)
    if close is None or _skip_ws(text, mask, close + 1, end) != end:
        return False
    i = _skip_ws(text, mask, i + 1, close)
    while i < close:
        name, j = _read_ident(text, i, close)
        j = _skip_ws(text, mask, j, close)
        if name not in {"all", "grind", "star", "try?"} or not text.startswith(":=", j):
            return False
        value_end = _term_end(text, mask, j + 2, close)
        atom = _bool_atom(text, mask, j + 2, value_end)
        if atom is None or (name == "all" and atom not in _EXPLICIT_FALSE):
            return False
        i = _skip_ws(text, mask, value_end + 1, close)
    return True


def _config_may_enable_all(text: str, mask: list[bool], i: int) -> bool:
    """Whether the optConfig may leave `LibrarySearchConfig.all` enabled.

    Apply items left to right. A later `-all` clears a prior flag or unknown
    configuration. Unqualified `false` and `Bool.false` can be shadowed, so
    only an anonymous or root-qualified constructor certifies an off value.
    """
    known_off = True
    end = len(text)
    while True:
        i = _skip_ws(text, mask, i, end)
        if i >= end:
            return not known_off
        if text[i] in "+-":
            # `posConfigItem` / `negConfigItem` require the adjacent identifier.
            ident, j = _read_ident(text, i + 1, end)
            if ident is None or mask[i + 1]:
                return not known_off
            if ident == "all":
                known_off = text[i] == "-"
            i = j
            continue
        if text[i] != "(":
            return not known_off
        name_at = _skip_ws(text, mask, i + 1, end)
        ident, j = _read_ident(text, name_at, end)
        j = _skip_ws(text, mask, j, end)
        if ident is None or not text.startswith(":=", j):
            return not known_off
        close = _match_bracket(text, mask, i, end)
        if close is None:
            return not known_off
        if ident == "all":
            known_off = _bool_atom(text, mask, j + 2, close) in _EXPLICIT_FALSE
        elif ident == "config":
            known_off = _config_has_all_off(text, mask, j + 2, close)
        i = close + 1


# Search tactics share their names with valid term identifiers. Restrict the
# bare apply? policy to tactic starts, not references such as `exact apply?`.
_TACTIC_START_RE = re.compile(r"(?<![\w.'])\bby\b|`\(\s*(?:tactic|tacticSeq)\s*\|")
_TACTIC_WRAPPER = (
    r"all_goals|any_goals|focus|try|repeat1'|repeat1|repeat'|repeat|"
    r"with_reducible_and_instances|with_reducible|with_unfolding_all|"
    r"with_unfolding_none|classical|unhygienic|show_term"
)
_TACTIC_LEAD_RE = re.compile(
    rf"(?:[({{·]\s*|\.\s+|(?:{_TACTIC_WRAPPER})\s+)*"
)
_TACTIC_ALT_RE = re.compile(r"(?:first|solve)\b")
_TACTIC_CASE_RE = re.compile(r"(?:case'?|next)\b[^\n]*=>\s*")
# `match`, `induction`, `cases` and `fun_induction` all open `| alt => tactic`
# branches with `with`; a bare `apply?` in one of those branches is in tactic
# position and can admit, so the branch opener must be recognized here.
_TACTIC_MATCH_RE = re.compile(r"(?:match|induction|cases|fun_induction)\b[^\n]*\bwith\b")
_TACTIC_SCOPE_RE = re.compile(r"set_option\s+\S+\s+.+?\s+in\b\s*")
_TACTIC_BODY_RE = re.compile(rf"(?:{_TACTIC_WRAPPER}|first|solve|[{{(·.]|\|)")

def _alt_seg_strip_leads(tail: str) -> str:
    while True:
        lead = _TACTIC_LEAD_RE.match(tail)
        tail = tail[lead.end():]
        scope = _TACTIC_SCOPE_RE.match(tail)
        if not scope:
            return tail
        tail = tail[scope.end():]


def _split_top_level_seq(text: str) -> list[str] | None:
    """Split on top-level `;`/`<;>` separators, or None if brackets break."""
    parts: list[str] = []
    depth = 0
    start = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth -= 1
            if depth < 0:
                return None
        elif depth == 0 and text.startswith("<;>", i):
            parts.append(text[start:i])
            i += 3
            start = i
            continue
        elif depth == 0 and ch == ";":
            parts.append(text[start:i])
            start = i + 1
        i += 1
    if depth != 0:
        return None
    parts.append(text[start:])
    return parts


def _top_level_arrow(segment: str) -> int:
    """Index of a segment's bracket-depth-0 `=>`, or -1."""
    depth = 0
    i = 0
    while i < len(segment):
        ch = segment[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth -= 1
            if depth < 0:
                return -1
        elif depth == 0 and segment.startswith("=>", i):
            return i
        i += 1
    return -1


def _plain_tactic_segment(segment: str) -> bool:
    """A sequenced segment carrying no opener of its own.

    A match-family opener, a `first`/`solve` head, a top-level alternative
    bar, an `exact`/`refine` head, or a `let` would make the segment a
    different (already handled or term) shape, so the alt-segment chain
    refuses it instead of guessing.
    """
    stripped = _alt_seg_strip_leads(segment.strip())
    if not stripped:
        return False
    if re.search(r"\blet\b", stripped):
        return False
    if re.match(r"(?:exact|refine)\b", stripped):
        return False
    if _TACTIC_ALT_RE.match(stripped) or _TACTIC_MATCH_RE.match(stripped):
        return False
    return "|" not in stripped


def _split_top_level_bars(text: str) -> list[str] | None:
    """Split on bracket-depth-0 alternative bars, or None if unbalanced."""
    parts: list[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(text):
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth -= 1
            if depth < 0:
                return None
        elif depth == 0 and ch == "|":
            parts.append(text[start:i])
            start = i + 1
    if depth != 0:
        return None
    parts.append(text[start:])
    return parts


def _plain_alt_walk(segment: str) -> tuple[bool, str | None]:
    """Walk a match-free alternative chain: `first | simp | omega`.

    Returns (True, final) for an alternative chain whose alternatives
    are plain tactic segments, where final is the last alternative
    when it is a plain tactic sequencing onward, or "" when the chain
    ends at a bare alternative bar or a wrapper head whose tactic
    body follows. A match-family alternative, a branch arrow, or an
    `exact`/`refine` alternative makes it a different (alt-carried or
    term) shape, so the chain is refused there.
    """
    rest = _alt_seg_strip_leads(segment.strip())
    head = _TACTIC_ALT_RE.match(rest)
    if not head:
        return False, None
    rest = rest[head.end():].lstrip()
    if not rest.startswith("|"):
        return False, None
    alternatives = _split_top_level_bars(rest[1:])
    if alternatives is None:
        return False, None
    final = ""
    for index, alternative in enumerate(alternatives):
        last = index == len(alternatives) - 1
        stripped = _alt_seg_strip_leads(alternative.strip())
        if not stripped:
            if last:
                return True, ""
            return False, None
        case_body, is_case = _strip_case_chain(stripped)
        if is_case:
            case_body = _alt_seg_strip_leads(case_body)
            # A `case`/`next` alternative (`first | case h => apply?`)
            # carries its body in tactic position exactly as a plain
            # alternative does; an empty body leaves the tactic to
            # what follows, and an alt head body carries the remaining
            # bars as its own alternatives.
            if not case_body:
                return (True, "") if last else (False, None)
            if re.match(r"(?:exact|refine)\b", case_body) or re.search(
                    r"\blet\b", case_body):
                return False, None
            if _TACTIC_ALT_RE.fullmatch(case_body):
                if last:
                    return True, ""
                nested = case_body + "|" + "|".join(alternatives[index + 1:])
                is_alt, final = _plain_alt_walk(nested)
                if not is_alt:
                    return False, None
                return True, nested if final else ""
            case_seq = _split_top_level_seq(case_body)
            if case_seq is None or any(
                    _top_level_arrow(part) >= 0 for part in case_seq):
                return False, None
            if all(_plain_tactic_segment(part) or _plain_alt_onward(part)
                   for part in case_seq):
                final = alternative.strip()
                continue
            return False, None
        if re.fullmatch(rf"(?:{_TACTIC_WRAPPER})(?:\s+(?:{_TACTIC_WRAPPER}))*",
                        alternative.strip()):
            # A wrapper head alone as the final alternative leaves its
            # tactic body to what follows (`first | try`); anywhere
            # else it carries no tactic of its own.
            return (True, "") if last else (False, None)
        seq = _split_top_level_seq(stripped)
        if seq is None or any(_top_level_arrow(part) >= 0 for part in seq):
            return False, None
        if all(_plain_tactic_segment(part) for part in seq):
            final = alternative.strip()
            continue
        return False, None
    return True, final


def _plain_alt_onward(segment: str) -> bool:
    """Whether a segment is a plain alternative chain sequencing onward."""
    is_alt, final = _plain_alt_walk(segment)
    return is_alt and bool(final)


def _branch_body_onward(body: str) -> bool:
    """Whether a branch body continues the surrounding tactic sequence.

    A plain tactic segment, or a match-free alternative chain whose
    last alternative is a plain tactic (`first | simp`), sequences
    onward exactly as a plain body does.
    """
    return _plain_tactic_segment(body) or _plain_alt_onward(body)


def _alt_carried_walk(segment: str) -> tuple[bool, str | None]:
    """Walk an alt-carried match chain: `first | match g with | _ =>`.

    Returns (True, last_body) when the segment is an alt-carried chain,
    where last_body is the final branch body (None when the chain is a
    bare opener whose branches follow), and (False, None) when it is
    not. Plain tactic alternatives may precede the match alternative
    (`first | simp | match g with | _ =>`): the chain sequences onward
    exactly as the match-first form does, so the walk skips plain
    alternatives until the match alternative opens its branches. An
    `exact`/`refine` alternative or branch body puts the following text
    in term position, so the chain is refused there. Multi-pattern
    branches (`| .some x | .none =>`) keep the pattern open across bars
    until the branch arrow.
    """
    rest = _alt_seg_strip_leads(segment.strip())
    head = _TACTIC_ALT_RE.match(rest)
    if not head:
        return False, None
    rest = rest[head.end():].lstrip()
    if not rest.startswith("|"):
        return False, None
    segments = rest[1:].split("|")
    match_at = None
    for index, seg in enumerate(segments):
        stripped = _alt_seg_strip_leads(seg.strip())
        case_body, is_case = _strip_case_chain(stripped)
        if is_case:
            case_body = _alt_seg_strip_leads(case_body)
            # A `case`/`next` alternative before the match alternative
            # (`first | case h => match g with | _ =>`) carries its
            # body at this level: a match body opens the chain, a
            # plain body sequences onward, an alt head body carries
            # the remaining bars as its own alternatives.
            if not case_body or re.match(r"(?:exact|refine)\b", case_body):
                return False, None
            if _TACTIC_MATCH_RE.fullmatch(case_body):
                match_at = index
                break
            if _TACTIC_ALT_RE.fullmatch(case_body):
                if index == len(segments) - 1:
                    return False, None
                nested = case_body + "|" + "|".join(segments[index + 1:])
                n_chain, n_body = _alt_carried_walk(nested)
                return (True, n_body) if n_chain else (False, None)
            case_seq = _split_top_level_seq(case_body)
            if case_seq is None or any(
                    _top_level_arrow(part) >= 0 for part in case_seq):
                return False, None
            if not all(_plain_tactic_segment(part) or _plain_alt_onward(part)
                       for part in case_seq):
                return False, None
            continue
        if _TACTIC_MATCH_RE.match(stripped):
            if not _TACTIC_MATCH_RE.fullmatch(stripped):
                return False, None
            match_at = index
            break
        seq = _split_top_level_seq(stripped)
        if seq is None or any(_top_level_arrow(part) >= 0 for part in seq):
            return False, None
        if not all(_plain_tactic_segment(part) for part in seq):
            return False, None
    if match_at is None:
        return False, None
    if match_at == len(segments) - 1:
        return True, None
    in_pattern = True
    last_body: str | None = None
    for index, seg in enumerate(segments[match_at + 1:], start=match_at + 1):
        last = index == len(segments) - 1
        arrow = _top_level_arrow(seg)
        if arrow < 0:
            if in_pattern and not last and seg.strip():
                continue
            return False, None
        body = _alt_seg_strip_leads(seg[arrow + 2:].strip())
        body, _case = _strip_case_chain(body)
        if re.match(r"(?:exact|refine)\b", body):
            return False, None
        if _TACTIC_ALT_RE.fullmatch(body) and not last:
            # A branch body that is itself an alt-carried chain
            # (`| _ => first | match h with | _ => simp`) carries the
            # remaining bars as its own alternatives, so the chain
            # continues at that nested level instead of ending here.
            nested = body + "|" + "|".join(segments[index + 1:])
            n_chain, n_body = _alt_carried_walk(nested)
            if not n_chain:
                # A branch body that is a match-free alternative chain
                # (`| _ => first | simp`) carries the remaining bars
                # as its own alternatives, so the chain continues at
                # that nested level instead of ending here.
                is_alt, final = _plain_alt_walk(nested)
                if not is_alt:
                    return False, None
                return True, nested if final else ""
            return True, n_body
        last_body = body
        in_pattern = bool(_TACTIC_MATCH_RE.fullmatch(body))
    if last_body is None:
        return False, None
    return True, last_body


def _alt_carried_match_kind(segment: str) -> str | None:
    """Kind of an alt-carried match chain: `first | match g with | _ =>`.

    Returns "branch" when the chain ends at a branch `=>` with an empty
    body, "opener" when it ends at a match-family opener whose branches
    follow, else None.
    """
    is_chain, last_body = _alt_carried_walk(segment)
    if not is_chain:
        return None
    if last_body is None:
        return "opener"
    if not last_body:
        return "branch"
    if _TACTIC_MATCH_RE.fullmatch(last_body):
        return "opener"
    return None


def _alt_carried_branch_open_body(segment: str) -> str | None:
    """Branch body of an alt-carried match that sequences onward.

    `first | match g with | _ => simp` opens an alt-carried match whose
    last branch body (`simp`) continues the surrounding tactic sequence.
    Returns that body when it is a plain tactic segment, else None.
    """
    is_chain, last_body = _alt_carried_walk(segment)
    if not is_chain or not last_body or not _branch_body_onward(last_body):
        return None
    return last_body


def _drop_unmatched_final_opener(text: str) -> str | None:
    """Drop a lone unmatched `(`/`{` opening the final alt-carried level."""
    stack: list[tuple[str, int]] = []
    for i, ch in enumerate(text):
        if ch in _OPEN_BRACKETS:
            stack.append((ch, i))
        elif ch in _CLOSE_BRACKETS:
            if not stack or stack[-1][0] != _CLOSE_BRACKETS[ch]:
                return None
            stack.pop()
    if len(stack) != 1 or stack[0][0] not in "({":
        return None
    at = stack[0][1]
    if _alt_carried_match_kind(text[at + 1:]) is None:
        return None
    return text[:at] + text[at + 1:]


def _drop_pending_final_opener(text: str) -> str | None:
    """Drop a lone unmatched `(`/`{` opening a pending final level.

    A pending parent whose final level is parenthesized or braced
    (`simp; first | match g with | _ => simp; (first | match h with
    | _ => try`) leaves the opener unmatched before the `apply?`
    line, so the top-level sequence split refuses the line. The
    remainder after the opener must itself be a branch level or a
    branch body sequencing onward, so a term parenthesis after
    `exact`/`refine` or a plain tactic remainder stays refused.
    """
    stack: list[tuple[str, int]] = []
    for i, ch in enumerate(text):
        if ch in _OPEN_BRACKETS:
            stack.append((ch, i))
        elif ch in _CLOSE_BRACKETS:
            if not stack or stack[-1][0] != _CLOSE_BRACKETS[ch]:
                return None
            stack.pop()
    if len(stack) != 1 or stack[0][0] not in "({":
        return None
    at = stack[0][1]
    rest = text[at + 1:]
    pending_rest = rest.rstrip()
    if pending_rest.endswith("<;>"):
        pending_rest = pending_rest[:-3]
    elif pending_rest.endswith(";"):
        pending_rest = pending_rest[:-1]
    if _level_kind(rest) not in ("alt-branch", "match-branch") \
            and _branch_open_body(rest) is None \
            and not _plain_alt_onward(pending_rest) \
            and _plain_alt_walk(pending_rest) != (True, ""):
        return None
    return text[:at] + rest


def _branch_seq_alt_carried_kind(text: str) -> str | None:
    """Kind of a sequenced alt-carried match with a sequenced branch.

    `simp; first | match g with | _ => simp; first | match h with | _ =>`
    sequences into an alt-carried match whose branch body itself
    sequences into another alt-carried match. Every sequenced part
    before an alt-carried level must be a plain tactic segment, and at
    least one branch body must sequence onward, so single-level chains
    stay with the sibling sequenced alt-carried patches. Returns
    "branch" when the chain ends at a branch `=>` with an empty body,
    "opener" when it ends at a match-family opener whose branches
    follow, else None.
    """
    parts = _split_top_level_seq(text.strip())
    if parts is None:
        # A parenthesized or braced final level (`simp; (first | match h
        # with | _ =>`) leaves its opener unmatched before the `apply?`;
        # drop that one opener and split again.
        trimmed = _drop_unmatched_final_opener(text.strip())
        if trimmed is None:
            return None
        parts = _split_top_level_seq(trimmed)
        if parts is None:
            return None
    if len(parts) < 2:
        return None
    first = _alt_seg_strip_leads(parts[0].strip())
    head = _TACTIC_ALT_RE.match(first)
    levels = 0
    sequenced_branch = False
    if head and first[head.end():].lstrip().startswith("|"):
        outer = first[head.end():].lstrip()[1:]
        if not all(_plain_tactic_segment(seg) for seg in outer.split("|")):
            # The first part is itself an alt-carried level whose
            # branch body sequences into the next level (`first |
            # simp | match g with | _ => omega; first | match h
            # with | _ =>`), so it counts as the first sequenced
            # branch level instead of a plain alternative head.
            if _alt_carried_branch_open_body(parts[0]) is None:
                return None
            levels = 1
            sequenced_branch = True
    elif _plain_tactic_segment(parts[0]):
        pass
    elif _branch_open_body(parts[0]) is not None:
        # A plain match level sequencing into the alt-carried level
        # (`match g with | _ => simp; first | match h with | _ =>`)
        # is the first sequenced branch level.
        levels = 1
        sequenced_branch = True
    else:
        return None
    for part in parts[1:-1]:
        if _plain_tactic_segment(part) or _plain_alt_onward(part):
            continue
        if _alt_carried_branch_open_body(part) is None:
            return None
        levels += 1
        sequenced_branch = True
    kind = _alt_carried_match_kind(parts[-1])
    if kind is None:
        return None
    levels += 1
    if levels < 2 or not sequenced_branch:
        return None
    return kind


def _branch_seq_segment_body_kind(text: str) -> str | None:
    """Kind of an alternative segment body sequencing branch levels.

    The segment body itself (`simp; first | match g with | _ => simp;
    first | match h with | _ =>`) carries no outer alternative head;
    the enclosing `first`/`solve` line above supplies it.
    """
    return _branch_seq_alt_carried_kind(text)


def _strip_leads_info(text: str) -> tuple[str, bool, bool]:
    """Strip tactic leads, reporting a bullet or wrapper lead seen."""
    bullet = False
    wrapper = False
    rest = text.strip()
    while True:
        lead = _TACTIC_LEAD_RE.match(rest)
        matched = rest[:lead.end()]
        if "·" in matched:
            bullet = True
        if re.search(rf"\b(?:{_TACTIC_WRAPPER})\b", matched):
            wrapper = True
        rest = rest[lead.end():]
        scope = _TACTIC_SCOPE_RE.match(rest)
        if not scope:
            return rest, bullet, wrapper
        rest = rest[scope.end():]


def _strip_case_prefix(text: str) -> tuple[str, bool]:
    """Drop a leading `case ... =>`/`next =>` header, if present.

    The header arrow is the bracket-depth-0 `=>`: a binder carrying
    its own arrow (`case h : (fun x => x) = id =>`) keeps the
    header open until the depth-0 arrow. Text whose brackets never
    balance back to depth 0 falls back to the first arrow, as
    before.
    """
    head = re.match(r"(?:case'?|next)\b", text)
    if not head:
        return text, False
    at = _top_level_arrow(text[head.end():])
    if at >= 0:
        pos = head.end() + at
        # A binder carrying its own depth-0 arrow (`case h : fun x
        # => x =>`) keeps the header open past that arrow: advance
        # while the binder so far names a `fun`/`match` term and the
        # text before the next depth-0 arrow stays header-like. A
        # `let` body (`case h => let f := fun x =>`) never advances:
        # its binder names no such term and `:=` bars the text.
        while re.search(r":\s*\(?\s*(?:fun|match)\b", text[head.end():pos]):
            nxt = _top_level_arrow(text[pos + 2:])
            if nxt < 0 or not _header_like(text[pos + 2:pos + 2 + nxt]):
                break
            pos = pos + 2 + nxt
        return text[pos + 2:].strip(), True
    at = text.find("=>", head.end())
    if at < 0:
        return text, False
    return text[at + 2:].strip(), True


def _header_like(text: str) -> bool:
    """Whether text can sit inside a `case` header before its arrow.

    Header text carries binders and binder terms only: no sequence
    separator, alternative bar, definition, or term head at bracket
    depth 0 or below (a continuation line may close brackets its
    header line opened, so depth may go negative).
    """
    if not text.strip():
        return False
    if ":=" in text or re.search(r"\b(?:exact|refine|let)\b", text):
        return False
    depth = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth -= 1
        elif depth <= 0 and (ch in ";|" or text.startswith("<;>", i)):
            return False
        i += 1
    return True


def _header_continuation(prefix: str) -> bool:
    """Whether a line prefix completes a split `case` header.

    Some `=>` in the prefix has only header-like text before it:
    `x =>`, `=> x) = id =>`, `x => match g with | _ =>`. A prefix
    opening with the arrow itself (`=> apply?` under `case h` /
    `x`, or under a binderless `next`) completes the header whose
    binders sit on the lines above; the rejoin check validates it.
    """
    if prefix.lstrip().startswith("=>"):
        return True
    start = 0
    while True:
        at = prefix.find("=>", start)
        if at < 0:
            return False
        if _header_like(prefix[:at]):
            return True
        start = at + 2


def _binder_only_line(text: str) -> bool:
    """Whether a line carries only split-header binder text.

    A header split over three lines puts a binder-only line between
    the header line and its arrow line (`case h` / `x` / `=>`): the
    line holds header-like text with no arrow of its own, so it
    joins the pending header instead of refusing the walk. It only
    accumulates while a header completion below already owes that
    header, and the rejoin check validates the whole header.
    """
    if "=>" in text or _TACTIC_START_RE.search(text):
        return False
    rest = _alt_seg_strip_leads(text.strip())
    if not rest or re.match(r"(?:case'?|next)\b", rest):
        return False
    if re.match(
            r"(?:macro|theorem|lemma|def|instance|abbrev|structure|"
            r"class|inductive|syntax|elab)\b", rest):
        return False
    return _header_like(rest)


def _quot_opened_kind(opened: str) -> str | None:
    """Kind of tactic sequence a quotation line leaves open.

    The text after a `(tactic|` opening may leave its sequence
    pending (`simp;`, `case h x => simp;`, a wrapper head), may
    hold a plain tactic the sequence continues from on the next
    line (`simp` over `apply?)`), or may open alternatives whose
    segments follow (`first`). A closing bracket that ends the
    quotation on the same line leaves nothing open.
    """
    text = re.sub(
        rf"^(?:·\s*|(?:{_TACTIC_WRAPPER})\s+)*", "", opened.strip())
    if not text.startswith("("):
        text = _alt_seg_strip_leads(text)
    if not text:
        return None
    depth = 0
    for ch in text:
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth -= 1
            if depth < 0:
                return None
    body, is_case = _strip_case_chain(text)
    return _quot_body_kind(body, is_case)


def _quot_branch_open_body(body: str) -> str | None:
    """Open branch body of a quotation match level the walks refuse.

    The branch walks refuse branch bodies headed by `exact`, an
    alternative chain, or a bullet (`match g with | _ => exact
    foo;`, `| _ => first | simp;`, `| _ => ·`), because in a `by`
    block those bodies need their own discharge checks. Inside a
    quotation the branch body is tactic syntax by construction,
    so its open body classifies the quotation directly: the last
    top-level segment must be a branch under a match opener the
    walks accept with a plain body.
    """
    bars = _split_top_level_bars(body)
    if not bars or len(bars) < 2:
        return None
    # The last branch segment carries the open body; an alternative
    # chain in that body (`| _ => first | simp;`) splits across
    # further bar segments, so the body rejoins them.
    for index in range(len(bars) - 1, 0, -1):
        segment = bars[index]
        arrow = _top_level_arrow(segment)
        if arrow < 0:
            continue
        head = segment[:arrow].strip()
        if not head or _TACTIC_ALT_RE.match(head) \
                or _TACTIC_MATCH_RE.match(head) \
                or re.match(r"(?:exact|refine|let)\b", head) \
                or not _header_like(head):
            continue
        probe = "|".join(bars[:index]) + " | _ => simp"
        if _branch_open_body(probe) is None \
                and _level_kind(probe) not in ("alt-branch", "match-branch"):
            continue
        after = segment[arrow + 2:].strip()
        if index + 1 < len(bars):
            after = after + " | " + " | ".join(
                part.strip() for part in bars[index + 1:])
        return after
    return None


def _quot_body_kind(body: str, is_case: bool) -> str | None:
    """Kind of sequence one quotation body leaves open.

    A case header whose body is still only bullet or wrapper leads
    (`case h x =>`, `case h x => ·`) leaves its tactic to the
    following line. A branch body sequencing onward (`match g with
    | _ => simp;`, `first | match g with | _ => simp`) leaves the
    quotation sequence pending exactly as a plain tactic body
    does, so the branch's open body classifies the quotation.
    """
    raw = body.strip()
    lead = _TACTIC_LEAD_RE.match(raw)
    rest_raw = raw[lead.end():]
    scope = _TACTIC_SCOPE_RE.match(rest_raw)
    if scope:
        rest_raw = rest_raw[scope.end():]
    if "(" in raw[:lead.end()] and rest_raw.rstrip().endswith(")"):
        candidate = "(" + rest_raw.rstrip()
        depth = 0
        wrapped = True
        for index, ch in enumerate(candidate):
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS:
                depth -= 1
                if depth == 0 and index < len(candidate) - 1:
                    wrapped = False
                    break
        if wrapped and depth == 0:
            # A parenthesized tactic sequence (`(simp)`,
            # `(exact `(tactic| simp))`) sequences onward as its
            # inner sequence does.
            inner, inner_case = _strip_case_chain(candidate[1:-1].strip())
            return _quot_body_kind(inner, inner_case or is_case)
    rest, bullet, wrapper = _strip_leads_info(body)
    if not rest:
        return "pending" if (is_case or bullet or wrapper) else None
    body = rest
    if _TACTIC_ALT_RE.fullmatch(body) or _plain_alt_walk(body) == (True, ""):
        return "opener"
    if _level_kind(body) in ("match-opener", "alt-opener"):
        return "opener"
    opened = _branch_open_body(body) or _branch_line_open_body(body)
    if opened is None:
        opened = _quot_branch_open_body(body)
    if opened is not None:
        inner, inner_case = _strip_case_chain(opened)
        return _quot_body_kind(inner, inner_case)
    core = body.rstrip()
    pending = core.endswith((";", "<;>"))
    if pending:
        core = core[:-3].rstrip() if core.endswith("<;>") else core[:-1].rstrip()
    wrapper_only = re.fullmatch(
        rf"(?:{_TACTIC_WRAPPER})(?:\s+(?:{_TACTIC_WRAPPER}))*",
        core) is not None
    parts = _split_top_level_seq(core)
    if parts is None:
        parts = [core]

    def plain_part(part: str) -> bool:
        part = part.strip()
        return bool(part) and not re.search(r"\blet\b", part) and (
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            or re.match(r"(?:exact|refine)\b", part) is not None)

    if len(parts) >= 2 and all(plain_part(part) for part in parts[:-1]):
        # A sequence ending at a branch whose body sequences onward
        # (`omega; match g with | _ => simp;`) leaves the quotation
        # pending through that branch body.
        last_open = _branch_open_body(parts[-1].strip()) \
            or _branch_line_open_body(parts[-1].strip()) \
            or _quot_branch_open_body(parts[-1].strip())
        if last_open is not None:
            inner, inner_case = _strip_case_chain(last_open)
            return _quot_body_kind(inner, inner_case)
    if pending or wrapper_only:
        if parts and all(plain_part(part) for part in parts):
            return "pending"
        return None
    bars = _split_top_level_bars(core)
    if parts and _top_level_arrow(core) < 0 \
            and all(plain_part(part) for part in parts) \
            and bars is not None and len(bars) == 1:
        # A plain tactic sequence inside an open quotation
        # sequences onto the following line exactly as it does in
        # a `by` block. A bar inside brackets is no alternative
        # bar: a closed inner quotation (`exact `(tactic| simp)`)
        # sequences onward like any plain tactic. An alternative
        # chain sequencing onward (`first | simp`) stays refused:
        # its following line may be a further alternative.
        return "pending"
    return None


def _case_header_pending(text: str) -> bool:
    """Whether text ends at an incomplete `case`/`next` header.

    Complete headers strip away first (`case h => case k`); what
    remains starts with `case`/`next` but carries no usable header
    arrow yet (`case h`, `case h : (fun x`).
    """
    rest = _alt_seg_strip_leads(text.strip())
    body, is_case = _strip_case_chain(rest)
    candidate = _alt_seg_strip_leads(body) if is_case else rest
    if not re.match(r"(?:case'?|next)\b", candidate):
        return False
    _body, complete = _strip_case_prefix(candidate)
    return not complete


def _header_pending_core(core: str) -> bool:
    """Whether a plain line ends at an incomplete `case` header.

    The header may stand alone, close a tactic sequence (`simp;
    case h`), close an alternative chain (`first | case h`), or
    sit in a branch body (`match g with | _ => case h`).
    """
    if _case_header_pending(core):
        return True
    parts = _split_top_level_seq(core)
    if parts and len(parts) >= 2 and _case_header_pending(parts[-1]) and all(
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            for part in parts[:-1]):
        return True
    bars = _split_top_level_bars(core)
    if bars and len(bars) >= 2 and _case_header_pending(bars[-1]):
        first = _alt_seg_strip_leads(bars[0].strip())
        first_body, first_case = _strip_case_chain(first)
        if first_case:
            first = _alt_seg_strip_leads(first_body)
        if _TACTIC_ALT_RE.match(first):
            return True
    arrow = _top_level_arrow(core)
    if arrow >= 0 and _case_header_pending(core[arrow + 2:]):
        return True
    return False


def _case_body_ok(body: str, apply_alone: bool) -> bool:
    """Whether a joined case body leaves `apply?` in tactic position."""
    body = _alt_seg_strip_leads(body.strip())
    if re.match(r"(?:exact|refine)\b", body) or re.search(r"\blet\b", body):
        return False
    if not body:
        return True
    if _level_kind(body) in ("alt-opener", "match-opener",
                              "alt-branch", "match-branch"):
        return True
    if _TACTIC_ALT_RE.fullmatch(body) or _plain_alt_walk(body) == (True, ""):
        return True
    core = body.rstrip()
    pending = core.endswith((";", "<;>"))
    if pending:
        core = core[:-3].rstrip() if core.endswith("<;>") else core[:-1].rstrip()
    parts = _split_top_level_seq(core)
    if parts is not None and all(
            not part.strip() or _plain_tactic_segment(part)
            or _plain_alt_onward(part) for part in parts):
        return pending or apply_alone
    return False


def _joined_term_body(joined: str) -> bool:
    """Whether a rejoined header ends in a term body.

    The innermost body (`exact`/`refine`/`let` behind the header, a
    branch arrow, or an alternative bar) keeps `apply?` in term
    position however the header was split.
    """
    text = _alt_seg_strip_leads(joined.strip())
    parts = _split_top_level_seq(text)
    if parts:
        text = parts[-1].strip() or (
            parts[-2].strip() if len(parts) >= 2 else text)
    bars = _split_top_level_bars(text)
    if bars and len(bars) >= 2:
        text = bars[-1].strip()
    arrow = _top_level_arrow(text)
    if arrow >= 0:
        after = _alt_seg_strip_leads(text[arrow + 2:].strip())
        body, is_case = _strip_case_chain(after)
        cand = _alt_seg_strip_leads(body) if is_case else after
        if re.match(r"(?:exact|refine)\b", cand) or re.search(
                r"\blet\b", cand):
            return True
    body, is_case = _strip_case_chain(_alt_seg_strip_leads(text))
    if is_case:
        inner = _alt_seg_strip_leads(body)
        if re.match(r"(?:exact|refine)\b", inner) or re.search(
                r"\blet\b", inner):
            return True
        if _top_level_arrow(inner) >= 0:
            return _joined_term_body(inner)
    return False


def _case_joined_ok(joined: str, apply_alone: bool) -> bool:
    """Whether a rejoined split header puts `apply?` in tactic position.

    The joined text is the header line plus its continuation prefix;
    it must pass the same checks the one-line form passes.
    """
    if _joined_term_body(joined):
        return False
    if _tactic_prefix(joined) or _alt_head_line(joined):
        return True
    if _alt_branch_prefix_kind(joined) is not None:
        return True
    parts = _split_top_level_seq(joined.strip())
    if parts and len(parts) >= 2 and all(
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            for part in parts[:-1]):
        last = parts[-1].strip()
        if _tactic_prefix(last) or _alt_branch_prefix_kind(last) is not None:
            return True
        body, is_case = _strip_case_chain(_alt_seg_strip_leads(last))
        if is_case and _case_body_ok(body, apply_alone):
            return True
    body, is_case = _strip_case_chain(_alt_seg_strip_leads(joined.strip()))
    if is_case:
        return _case_body_ok(body, apply_alone)
    arrow = _top_level_arrow(joined)
    if arrow >= 0:
        body, is_case = _strip_case_chain(
            _alt_seg_strip_leads(joined[arrow + 2:].strip()))
        if is_case:
            return _case_body_ok(body, apply_alone)
    return False


def _segment_case_joined_ok(seg: str, apply_alone: bool) -> bool:
    """Whether a rejoined split segment header admits `apply?`."""
    body, is_case = _strip_case_chain(_alt_seg_strip_leads(seg.strip()))
    if is_case:
        return _case_body_ok(body, apply_alone)
    arrow = _top_level_arrow(seg)
    if arrow >= 0:
        body, is_case = _strip_case_chain(
            _alt_seg_strip_leads(seg[arrow + 2:].strip()))
        if is_case:
            return _case_body_ok(body, apply_alone)
    if _level_kind(seg.strip()) in ("alt-branch", "match-branch"):
        return True
    return _alt_branch_prefix_kind(seg) is not None


def _strip_case_chain(text: str) -> tuple[str, bool]:
    """Drop chained leading `case`/`next` headers, if present.

    A body behind chained headers (`case h => case k => apply?`,
    `case h => next => apply?`) sits in tactic position exactly as
    a body behind one header does; bullet or wrapper leads between
    headers do not break the chain.
    """
    body, is_case = _strip_case_prefix(text)
    if not is_case:
        return text, False
    while body:
        nxt, chained = _strip_case_prefix(_alt_seg_strip_leads(body))
        if not chained:
            break
        body = nxt
    return body, True


def _plain_match_kind(segment: str) -> str | None:
    """Kind of a plain match-family chain: `match g with | _ =>`.

    Returns "branch" when the chain ends at a branch `=>` with an
    empty body, "opener" when it ends at the opener whose branches
    follow, else None. A branch body opening with `exact`/`refine`
    puts the following text in term position, so the chain is refused
    there. Multi-pattern branches keep the pattern open across bars
    until the branch arrow.
    """
    rest = _alt_seg_strip_leads(segment.strip())
    if not _TACTIC_MATCH_RE.match(rest):
        return None
    segments = rest.split("|")
    if not _TACTIC_MATCH_RE.fullmatch(_alt_seg_strip_leads(segments[0].strip())):
        return None
    if len(segments) == 1:
        return "opener"
    in_pattern = True
    last_body: str | None = None
    for index, seg in enumerate(segments[1:], start=1):
        last = index == len(segments) - 1
        arrow = _top_level_arrow(seg)
        if arrow < 0:
            if in_pattern and not last and seg.strip():
                continue
            return None
        body = _alt_seg_strip_leads(seg[arrow + 2:].strip())
        if re.match(r"(?:exact|refine)\b", body):
            return None
        if _TACTIC_ALT_RE.fullmatch(body) and not last:
            # A branch body that is itself an alt-carried chain
            # (`| _ => first | match h with | _ => simp`) carries the
            # remaining bars as its own alternatives, so the chain
            # continues at that nested level instead of ending here.
            nested = body + "|" + "|".join(segments[index + 1:])
            n_chain, n_body = _alt_carried_walk(nested)
            if not n_chain:
                # A branch body that is a match-free alternative chain
                # (`| _ => first | simp`) carries the remaining bars
                # as its own alternatives at that nested level.
                is_alt, final = _plain_alt_walk(nested)
                if not is_alt:
                    return None
                last_body = nested if final else ""
                break
            if n_body is None:
                return "opener"
            last_body = n_body
            break
        last_body = body
        in_pattern = bool(_TACTIC_MATCH_RE.fullmatch(body))
    if last_body is None:
        return None
    if not last_body:
        return "branch"
    if _TACTIC_MATCH_RE.fullmatch(last_body):
        return "opener"
    return None


def _plain_match_branch_open_body(segment: str) -> str | None:
    """Branch body of a plain match that sequences onward.

    `match g with | _ => simp` opens a match whose last branch body
    (`simp`) continues the surrounding tactic sequence. Returns that
    body when it is a plain tactic segment, else None.
    """
    rest = _alt_seg_strip_leads(segment.strip())
    if not _TACTIC_MATCH_RE.match(rest):
        return None
    segments = rest.split("|")
    if not _TACTIC_MATCH_RE.fullmatch(_alt_seg_strip_leads(segments[0].strip())):
        return None
    if len(segments) == 1:
        return None
    in_pattern = True
    last_body: str | None = None
    for index, seg in enumerate(segments[1:], start=1):
        last = index == len(segments) - 1
        arrow = _top_level_arrow(seg)
        if arrow < 0:
            if in_pattern and not last and seg.strip():
                continue
            return None
        body = _alt_seg_strip_leads(seg[arrow + 2:].strip())
        if re.match(r"(?:exact|refine)\b", body):
            return None
        if _TACTIC_ALT_RE.fullmatch(body) and not last:
            # A branch body that is itself an alt-carried chain
            # (`| _ => first | match h with | _ => simp`) carries the
            # remaining bars as its own alternatives, so the chain
            # continues at that nested level instead of ending here.
            nested = body + "|" + "|".join(segments[index + 1:])
            n_chain, n_body = _alt_carried_walk(nested)
            if not n_chain:
                # A branch body that is a match-free alternative chain
                # (`| _ => first | simp`) carries the remaining bars
                # as its own alternatives at that nested level.
                is_alt, final = _plain_alt_walk(nested)
                if not is_alt:
                    return None
                last_body = nested if final else ""
                break
            last_body = n_body
            break
        last_body = body
        in_pattern = bool(_TACTIC_MATCH_RE.fullmatch(body))
    if not last_body or not _branch_body_onward(last_body):
        return None
    return last_body


def _branch_open_body(segment: str) -> str | None:
    """Branch body of an alt-carried or plain match sequencing onward."""
    return (_alt_carried_branch_open_body(segment)
            or _plain_match_branch_open_body(segment))


def _branch_line_open_body(segment: str) -> str | None:
    """Branch body of a segment line whose body is a branch-open chain.

    `_ => first | match h with | _ => simp` is a match branch whose
    body is itself an alt-carried chain sequencing onward. The
    pattern head carries no tactic start of its own, so the segment
    opens a branch exactly when the body after the arrow does.
    """
    arrow = _top_level_arrow(segment)
    if arrow < 0:
        return None
    head = segment[:arrow].strip()
    if not head or _TACTIC_ALT_RE.match(head) \
            or _TACTIC_MATCH_RE.match(head) \
            or re.match(r"(?:exact|refine)\b", head):
        return None
    body = segment[arrow + 2:].strip()
    body, _case = _strip_case_chain(body)
    opened = _branch_open_body(body)
    if opened is not None:
        return opened
    # A branch body that is a match-free alternative chain
    # (`| _ => first | simp`) sequences onward as a plain body does.
    return body if _plain_alt_onward(body) else None

def _level_kind(segment: str) -> str | None:
    """Kind of one match level: alt/match branch or opener."""
    kind = _alt_carried_match_kind(segment)
    if kind:
        return "alt-" + kind
    kind = _plain_match_kind(segment)
    if kind:
        return "match-" + kind
    return None


def _prefix_parts_kind(parts: list[str]) -> str | None:
    """Kind of sequenced parts ending at a match branch.

    A single alt-carried branch, a sequence ending at an alt-carried
    or plain match branch whose earlier parts are plain tactic
    segments, or a sequence whose branch body sequences into a plain
    match branch. A branch body sequencing into another alt-carried
    branch is the branch-sequenced chain handled above, so it is
    refused here.
    """
    if len(parts) == 1:
        return "alt-branch" if _level_kind(parts[0]) == "alt-branch" else None
    last = _level_kind(parts[-1])
    if last not in ("alt-branch", "match-branch"):
        return None
    branch_open = False
    for part in parts[:-1]:
        if _plain_tactic_segment(part) or _plain_alt_onward(part):
            continue
        if _branch_open_body(part) is None:
            return None
        branch_open = True
    if last == "alt-branch":
        return None if branch_open else "seq-alt-branch"
    return "branchseq-match-branch" if branch_open else "seq-match-branch"


def _alt_branch_prefix_kind(text: str) -> str | None:
    """Kind of an `apply?` line prefix ending at a match branch.

    The prefix carries no tactic start of its own; the parent walk
    still has to discharge it at the tactic start that opened the
    block, crossing a parent the older walks refuse. A lone
    unmatched `(`/`{` opening the prefix is dropped, as for the
    branch-sequenced final level.
    """
    if _TACTIC_START_RE.search(text) or ":=" in text:
        return None
    stripped = text.strip()
    parts = _split_top_level_seq(stripped)
    if parts is None:
        stack: list[tuple[str, int]] = []
        for i, ch in enumerate(stripped):
            if ch in _OPEN_BRACKETS:
                stack.append((ch, i))
            elif ch in _CLOSE_BRACKETS:
                if not stack or stack[-1][0] != _CLOSE_BRACKETS[ch]:
                    return None
                stack.pop()
        if len(stack) != 1 or stack[0][0] not in "({":
            return None
        at = stack[0][1]
        parts = _split_top_level_seq(stripped[at + 1:])
        if parts is None:
            return None
    if _level_kind(stripped) == "alt-branch":
        # The whole prefix is one alt-carried branch whose sequenced
        # alternative (`first | simp; omega | match h with | _ =>`)
        # the sequence split cuts across, so the parts alone do not
        # show the branch. A branch line carrying that branch as its
        # body (`_ => first | simp; omega | match h with | _ =>`)
        # still owes its plain opener above, so it is not claimed
        # here; the branch-body route discharges it.
        return "alt-branch"
    return _prefix_parts_kind(parts)


def _opener_seq_kind(text: str) -> str | None:
    """Kind of a sequence ending at an alt-carried opener."""
    parts = _split_top_level_seq(text.strip())
    if not parts or _level_kind(parts[-1]) != "alt-opener":
        return None
    if not all(_plain_tactic_segment(part) for part in parts[:-1]):
        return None
    return "alt-opener" if len(parts) == 1 else "seq-alt-opener"


def _pending_kind(core: str) -> str | None:
    """Kind of a line ending at a sequence separator inside a branch.

    `simp; first | match g with | _ => simp;` leaves the branch body
    sequenced with its separator pending: the following line
    continues that branch body. Every part before the separator must
    be a plain tactic segment or a branch body sequencing onward,
    with at least one branch body among them.
    """
    stripped = core.rstrip()
    if stripped.endswith("<;>"):
        stripped = stripped[:-3]
    elif stripped.endswith(";"):
        stripped = stripped[:-1]
    else:
        return None
    parts = _split_top_level_seq(stripped)
    if parts is None:
        dropped = _drop_pending_final_opener(stripped)
        if dropped is not None:
            parts = _split_top_level_seq(dropped)
    if not parts:
        return None
    if _alt_carried_branch_open_body(stripped) is not None:
        # The whole line is one alt-carried chain whose branch body
        # sequences onward, with a sequenced alternative (`first |
        # simp; omega | match h with | _ => simp;`) the sequence
        # split cuts across, so the parts alone do not show it. A
        # plain match pending parent stays refused here: it is the
        # continuation territory the sibling walk owns.
        return "pending"
    arrow = _top_level_arrow(stripped)
    if arrow > 0 and ";" not in stripped[:arrow] \
            and _branch_line_open_body(stripped) is not None:
        # A branch line whose body is that same alt-carried chain
        # (`_ => first | simp; omega | match h with | _ => simp;`)
        # sequences onward the same way; the pattern head before the
        # arrow carries no sequence of its own.
        return "pending"
    branch_open = False
    for part in parts:
        if _plain_tactic_segment(part) or _plain_alt_onward(part):
            continue
        if _branch_open_body(part) is None \
                and _branch_line_open_body(part) is None:
            return None
        branch_open = True
    return "pending" if branch_open else None


def _wrapper_pending_kind(core: str) -> str | None:
    """Kind of a branch parent line ending at a wrapper head.

    `simp; first | match g with | _ => try` leaves the wrapper's
    tactic body to the following line. Returns the branch parent
    kind under the trailing wrapper, else None.
    """
    stripped = core.rstrip()
    trimmed = stripped
    while True:
        match = re.search(rf"\s+(?:{_TACTIC_WRAPPER})\s*$", trimmed)
        if not match:
            break
        trimmed = trimmed[:match.start()].rstrip()
    if trimmed == stripped:
        return None
    if _level_kind(trimmed) in ("alt-branch", "match-branch"):
        return "branch"
    arrow = _top_level_arrow(trimmed)
    if arrow >= 0 and _level_kind(trimmed[arrow + 2:].strip()) in (
            "alt-branch", "match-branch"):
        return "branch"
    if arrow >= 0 and _plain_alt_walk(trimmed[arrow + 2:].strip()) == (True, ""):
        # A branch body that is a match-free alternative chain ending
        # at its wrapper alternative (`| _ => first | try`) leaves
        # the wrapper's tactic body to the following line.
        return "branch"
    if _pending_kind(trimmed):
        # A branch body sequenced with its separator pending under
        # the wrapper (`| _ => first | simp; try`) leaves the
        # wrapper's tactic body to the following line.
        return "branch"
    parts = _split_top_level_seq(trimmed)
    dropped = None
    if parts is None:
        dropped = _drop_pending_final_opener(trimmed)
        if dropped is not None:
            if _level_kind(dropped) in ("alt-branch", "match-branch"):
                return "branch"
            parts = _split_top_level_seq(dropped)
    if not trimmed.endswith("=>") and dropped is None \
            and not trimmed.rstrip().endswith("|"):
        return None
    if parts and len(parts) >= 2 and (
            _level_kind(parts[-1]) in ("alt-branch", "match-branch")
            or _plain_alt_walk(parts[-1]) == (True, "")) and all(
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            or _branch_open_body(part) is not None
            for part in parts[:-1]):
        return "branch"
    if parts:
        branch_open = False
        for part in parts:
            if _plain_tactic_segment(part) or _plain_alt_onward(part):
                continue
            if _branch_open_body(part) is None \
                    and _branch_line_open_body(part) is None:
                return None
            branch_open = True
        if branch_open:
            return "branch"
    return None


def _alt_head_line(text: str) -> bool:
    """Whether a line carries the alternative head a segment owes.

    The head may sit behind bullet or wrapper leads, a `case`/`next`
    header, or a plain tactic sequence (`case h => first`,
    `simp; first`, `\u00b7 first`), and may carry a first plain
    segment on the same line (`first | simp`).
    """
    rest, _bullet, _wrapper = _strip_leads_info(text.strip())
    core, _case = _strip_case_chain(rest)
    parts = _split_top_level_seq(core)
    if not parts:
        return False
    if not all(_plain_tactic_segment(part) for part in parts[:-1]):
        return False
    tail = parts[-1].strip()
    head = _TACTIC_ALT_RE.match(tail)
    if not head:
        return False
    after = tail[head.end():].strip()
    if not after:
        return True
    if not after.startswith("|"):
        return False
    return all(_plain_tactic_segment(seg) for seg in after[1:].split("|"))


def _segment_branch_pending(after: str) -> bool:
    """Whether a branch segment body sequences onto the next line.

    The body may end at a pending separator or wrapper head
    (`simp;`, `simp <;>`, `try`), may be only bullet leads (`·`),
    may be a case header whose body follows, or may be a plain
    tactic or alternative chain the sequence continues from
    (`simp`, `first | simp`). A `let` body and a term body
    carrying its own arrow or bar stay refused.
    """
    rest, bullet, wrapper = _strip_leads_info(after)
    if not rest:
        return bullet or wrapper
    body, is_case = _strip_case_chain(rest)
    body, bullet, wrapper = _strip_leads_info(body)
    if not body:
        return is_case or bullet or wrapper
    if re.search(r"\blet\b", body):
        return False
    core = body.rstrip()
    pending = core.endswith((";", "<;>"))
    if pending:
        core = core[:-3].rstrip() if core.endswith("<;>") else core[:-1].rstrip()
    wrapper_only = re.fullmatch(
        rf"(?:{_TACTIC_WRAPPER})(?:\s+(?:{_TACTIC_WRAPPER}))*",
        core) is not None
    parts = _split_top_level_seq(core)
    if parts is None:
        return False

    def plain_part(part: str) -> bool:
        part = part.strip()
        return bool(part) and (
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            or re.match(r"(?:exact|refine)\b", part) is not None)

    if pending or wrapper_only:
        return bool(parts) and all(plain_part(part) for part in parts)
    if len(parts) == 1 and _top_level_arrow(core) < 0 \
            and plain_part(core):
        return True
    return False


def _case_empty_branch_body(text: str) -> bool:
    """Whether a branch parent's branch body is an empty case header.

    `first | match g with | _ => case h x =>` and `match g with |
    _ => case h x =>` leave the case body to the following line,
    exactly as a bare case header does, so the branch parent
    carries case structure the older walks refuse.
    """
    opened = _branch_open_body(text) or _quot_branch_open_body(text)
    if opened is None:
        return False
    inner, inner_case = _strip_case_chain(
        _alt_seg_strip_leads(opened.strip()))
    return inner_case and not _alt_seg_strip_leads(inner)


def _plain_pending_line(text: str) -> bool:
    """Whether a plain line sequences onto the following line.

    A plain tactic line ending at a pending separator or wrapper
    head (`simp;`, `simp <;>`, `try`), a plain tactic the
    sequence continues from (`simp`, `exact foo`), an alternative
    chain sequencing onward (`first | simp`), or a case header
    whose body sequences onward (`case k y => simp;`) continues
    on the following line. It passes only provisionally:
    discharge still requires a new parent above it, so a plain
    tactic parent under a plain `by` stays with the sibling
    continuation walk. A `let` body and a term body carrying its
    own top-level arrow stay refused.
    """
    rest, bullet, wrapper = _strip_leads_info(text.strip())
    if not rest:
        return bullet or wrapper
    body, is_case = _strip_case_chain(rest)
    body, bullet, wrapper = _strip_leads_info(body)
    if not body:
        return is_case or bullet or wrapper
    if re.search(r"\blet\b", body):
        return False
    core = body.rstrip()
    pending = core.endswith((";", "<;>"))
    if pending:
        core = core[:-3].rstrip() if core.endswith("<;>") else core[:-1].rstrip()
    wrapper_only = re.fullmatch(
        rf"(?:{_TACTIC_WRAPPER})(?:\s+(?:{_TACTIC_WRAPPER}))*",
        core) is not None
    parts = _split_top_level_seq(core)
    if parts is None:
        return False

    def plain_part(part: str) -> bool:
        part = part.strip()
        return bool(part) and (
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            or re.match(r"(?:exact|refine)\b", part) is not None)

    if pending or wrapper_only:
        return bool(parts) and all(plain_part(part) for part in parts)
    bars = _split_top_level_bars(core)
    return bool(parts) and _top_level_arrow(core) < 0 \
        and all(plain_part(part) for part in parts) and (
            bars is not None and len(bars) == 1
            or _plain_alt_onward(parts[-1].strip()))


def _parent_line_info(body: str) -> tuple[str | None, str | None, dict]:
    """Classify a parent line the older walks refuse to cross.

    Returns the parent category, a subkind, and lead facts (bullet,
    wrapper, case). Categories: a plain alt-carried branch or opener
    parent, a sequenced branch parent, a plain match branch parent,
    an alternative segment opener or branch parent, a branch line
    carrying an alt-carried opener, an outer alt-carried opener, a
    sequence separator or wrapper pending inside a branch, and a
    wrapper-led case header.
    """
    text = body.strip()
    if text.startswith("|"):
        seg = text[1:].strip()
        if _pending_kind(seg) or _wrapper_pending_kind(seg):
            return "segment-pending", "pending", {}
        for start in _TACTIC_START_RE.finditer(seg):
            if "tactic" not in start.group(0):
                continue
            opened = re.sub(
                rf"^(?:·\s*|(?:{_TACTIC_WRAPPER})\s+)*",
                "", seg[start.end():].strip())
            if not opened.startswith("("):
                opened = _alt_seg_strip_leads(opened)
            quot_kind = _quot_opened_kind(opened)
            if quot_kind == "pending":
                # A segment carrying a quotation whose sequence is
                # pending (`| exact `(tactic| simp;`, `| _ => exact
                # `(tactic| simp;`) continues inside the quotation
                # on the following line, as a plain quotation line
                # does; it owes the head above it.
                return "segment-pending", "quot-pending", {}
            if quot_kind == "opener":
                # A segment carrying a quotation that opens
                # alternatives or branches (`| exact `(tactic|
                # match g with`) carries the segments below it
                # inside the quotation.
                return "segment-opener", "quot-opener", {}
        seg_rest, seg_bullet, _seg_wrapper = _strip_leads_info(seg)
        if seg_bullet and not seg_rest:
            # A segment consisting only of a bullet (`| ·`) leaves
            # its tactic to the following line under the enclosing
            # alternative head.
            return "segment-pending", "pending", {}
        if seg_bullet and _segment_branch_pending(seg_rest):
            # A bullet-led segment whose tactic sequences onward
            # (`| · simp;`) continues on the following line under
            # the enclosing alternative head.
            return "segment-pending", "pending", {}
        # A plain alternative segment whose separator or wrapper is
        # pending (`| simp;`, `| simp; try`, `| try`) sequences into
        # the following line exactly as a branch-carried pending
        # segment does; it owes the enclosing alternative head. An
        # `exact`/`refine` segment stays refused.
        seg_parts = _split_top_level_seq(seg)
        if seg_parts and _top_level_arrow(seg) < 0:
            last = seg_parts[-1].strip()
            wrapper_last = re.fullmatch(
                rf"(?:{_TACTIC_WRAPPER})(?:\s+(?:{_TACTIC_WRAPPER}))*",
                last) is not None
            body_parts = seg_parts[:-1] if wrapper_last else seg_parts
            if (seg.endswith((";", "<;>")) or wrapper_last) and all(
                    not part.strip()
                    or _plain_tactic_segment(part)
                    or _plain_alt_onward(part)
                    for part in body_parts) and (
                    any(part.strip() for part in body_parts)
                    or wrapper_last):
                return "segment-pending", "plain-pending", {}
            seg_bars = _split_top_level_bars(seg)
            if not re.match(r"(?:case'?|next)\b",
                            _alt_seg_strip_leads(seg.strip())) and all(
                    part.strip() and (
                    _plain_tactic_segment(part)
                    or _plain_alt_onward(part))
                    for part in seg_parts) and (
                    seg_bars is not None and len(seg_bars) == 1
                    or _plain_alt_onward(seg_parts[-1].strip())):
                # A plain segment whose tactic sequences onto
                # the following line (`| simp` over `apply?`)
                # continues there exactly as the pending
                # separator form does; an `exact` segment stays
                # refused.
                return "segment-pending", "plain-pending-nl", {}
        if _case_header_pending(seg) or (
                _top_level_arrow(seg) >= 0 and _case_header_pending(
                    seg[_top_level_arrow(seg) + 2:])):
            # A segment whose `case` header is split across lines
            # (`| case h`, `| match g with | _ => case h`) is
            # completed by the continuation line below it.
            return "segment-case-header-pending", None, {"seg_core": seg.strip()}
        case_body, is_case = _strip_case_chain(_alt_seg_strip_leads(seg.strip()))
        if is_case:
            case_body = _alt_seg_strip_leads(case_body)
            # A segment carrying a `case`/`next` header owes the
            # enclosing alternative head as a segment branch does:
            # an empty or pending body continues on the following
            # line, an opener body opens its branches there, a
            # branch body carries its branch, and a plain body
            # sequences onward. A term body stays refused.
            if re.match(r"(?:exact|refine)\b", case_body) or re.search(
                    r"\blet\b", case_body):
                return None, None, {}
            if not case_body:
                return "segment-pending", "pending", {}
            level = _level_kind(case_body)
            if level in ("alt-opener", "match-opener"):
                return "segment-opener", level, {}
            if _TACTIC_ALT_RE.fullmatch(case_body) or _plain_alt_walk(
                    case_body) == (True, ""):
                # A case body that is a bare alternative head or a
                # chain ending at a bare bar opens its alternatives
                # on the following lines.
                return "segment-opener", "alt-opener", {}
            if level in ("alt-branch", "match-branch"):
                return "segment-branch", level, {}
            body_core = case_body.rstrip()
            pending = body_core.endswith((";", "<;>"))
            if pending:
                body_core = body_core[:-3].rstrip() if body_core.endswith(
                    "<;>") else body_core[:-1].rstrip()
            wrapper_only = re.fullmatch(
                rf"(?:{_TACTIC_WRAPPER})(?:\s+(?:{_TACTIC_WRAPPER}))*",
                body_core) is not None
            body_parts = _split_top_level_seq(body_core)
            if body_parts is not None and all(
                    not part.strip() or _plain_tactic_segment(part)
                    or _plain_alt_onward(part) for part in body_parts):
                if pending or wrapper_only:
                    return "segment-pending", "pending", {}
                return "segment-branch", "branch-open", {}
            return None, None, {}
        arrow = _top_level_arrow(seg)
        if arrow >= 0:
            after = seg[arrow + 2:].strip()
            after_body, after_case = _strip_case_chain(
                _alt_seg_strip_leads(after))
            after_body = _alt_seg_strip_leads(after_body)
            if after_case and after_body:
                # A branch body behind a `case`/`next` header whose
                # separator is pending (`| _ => case h => simp;`)
                # continues on the following line inside its branch.
                body_core = after_body.rstrip()
                if body_core.endswith((";", "<;>")):
                    body_core = body_core[:-3].rstrip() if body_core.endswith(
                        "<;>") else body_core[:-1].rstrip()
                    body_parts = _split_top_level_seq(body_core)
                    if body_parts is not None and all(
                            not part.strip() or _plain_tactic_segment(part)
                            or _plain_alt_onward(part)
                            for part in body_parts):
                        return "segment-pending", "pending", {}
                after = after_body
            if after:
                opener = _opener_seq_kind(after)
                if opener:
                    return "branch-carrying-opener", opener, {}
            kind = _alt_branch_prefix_kind(seg)
            if kind:
                return "segment-branch", kind, {}
            level = _level_kind(seg)
            if level in ("match-branch", "alt-branch"):
                return "segment-branch", level, {}
            if _branch_open_body(seg) is not None:
                return "segment-branch", "branch-open", {}
            opener_body, _opener_case = _strip_case_chain(
                _alt_seg_strip_leads(after))
            opener_body = _alt_seg_strip_leads(opener_body)
            opener_level = _level_kind(opener_body)
            if opener_level is None and (
                    _TACTIC_MATCH_RE.fullmatch(opener_body)
                    or _TACTIC_ALT_RE.fullmatch(opener_body)):
                opener_level = "match-opener" if _TACTIC_MATCH_RE.fullmatch(
                    opener_body) else "alt-opener"
            if opener_level is None:
                opener_parts = _split_top_level_seq(opener_body)
                if opener_parts and len(opener_parts) >= 2 and all(
                        _plain_tactic_segment(part)
                        or _plain_alt_onward(part)
                        for part in opener_parts[:-1]):
                    tail_level = _level_kind(opener_parts[-1].strip())
                    if tail_level in ("match-opener", "alt-opener"):
                        opener_level = tail_level
            if opener_level in ("match-opener", "alt-opener"):
                # A branch segment whose body is itself an opener
                # (`| _ => match h with`, `| _ => first`, `| _ =>
                # omega; match h with`) carries the nested
                # branches below it and owes the opener above it,
                # exactly as a segment carrying an opener does. It
                # passes only provisionally: a plain match opener
                # above it stays with the sibling nested-opener
                # walk.
                return "segment-opener", "branch-opener", {}
            if after and _segment_branch_pending(after):
                # A branch segment whose body sequences onward
                # (`| _ => simp;`, `| _ => simp`, `| _ => try`,
                # `| _ => ·`) continues on the following line. It
                # counts only when the opener above it carries
                # alternative, case, bullet, wrapper, or quotation
                # structure; a plain match opener above it stays
                # with the sibling continuation walk.
                return "segment-pending", "branch-pending", {}
            return None, None, {}
        level = _level_kind(seg)
        if level in ("match-opener", "alt-opener"):
            return "segment-opener", level, {}
        seg_core = _alt_seg_strip_leads(seg.strip())
        if _TACTIC_ALT_RE.fullmatch(seg_core) or _plain_alt_walk(
                seg_core) == (True, ""):
            # A segment that is a bare alternative head or a chain
            # ending at a bare bar (`| first`, `| first | omega |`)
            # opens its alternatives on the following lines and owes
            # the enclosing alternative head.
            return "segment-opener", "alt-opener", {}
        return None, None, {}
    rest, bullet, wrapper = _strip_leads_info(text)
    core, case = _strip_case_chain(rest)
    info = {"bullet": bullet, "wrapper": wrapper, "case": case}
    if case and not _alt_seg_strip_leads(core):
        # A case header whose body is still only bullet or wrapper
        # leads (`case h => ·`, `case h => try`) leaves its tactic
        # to the following line, as an empty wrapper-led case body
        # does.
        if bullet or wrapper or core.strip():
            return "wrapper-case", None, info
        return None, None, info
    if _header_pending_core(rest):
        # A `case` header split across lines (`case h`, `first |
        # case h`, `match g with | _ => case h`) is completed by
        # the continuation line below it.
        return "case-header-pending", None, {**info, "header_core": rest}
    for start in _TACTIC_START_RE.finditer(text):
        opened = re.sub(
            rf"^(?:·\s*|(?:{_TACTIC_WRAPPER})\s+)*",
            "", text[start.end():].strip())
        if not opened.startswith("("):
            opened = _alt_seg_strip_leads(opened)
        if _header_pending_core(opened):
            # A quotation opening onto a split header (`(tactic|
            # case h`) completes the same way.
            return "case-header-pending", None, {**info, "header_core": opened}
        quot_kind = _quot_opened_kind(opened) if "tactic" in start.group(0) else None
        if quot_kind == "pending":
            # A quotation leaving its tactic sequence pending
            # (`(tactic| simp;`, `(tactic| case h x => simp;`)
            # continues on the following line inside the quotation.
            return "seq-pending", "quot-pending", info
        if quot_kind == "opener":
            # A quotation opening alternatives (`(tactic| first`)
            # carries the segments below it.
            return "quot-opener", "alt-opener", info
    if not re.match(r"(?:case'?|next)\b", rest) and _header_continuation(text) \
            and not _TACTIC_START_RE.search(text) and not re.match(
                r"(?:macro|theorem|lemma|def|instance|abbrev|structure|"
                r"class|inductive|syntax|elab)\b", rest):
        # A line completing a split header (`x =>`, `x => simp;`,
        # `=> x) =`) joins the header line above it. A declaration
        # line carrying its own arrow (`macro ... => `(tactic|`)
        # completes no header.
        return "case-header-completion", None, {"continuation": text}
    pending = _pending_kind(core)
    if pending:
        return "seq-pending", pending, info
    if _wrapper_pending_kind(core):
        return "wrapper-pending", "branch", info
    branch_open = _branch_open_body(core)
    if branch_open is not None and not _case_empty_branch_body(core):
        # A branch parent whose branch body sequences onward
        # (`first | match g with | _ => simp`, `match g with |
        # _ => simp`) continues its branch body on the following
        # line, exactly as the pending-separator form does. A
        # branch body that is an empty case header stays with
        # the sibling continuation walk.
        return "seq-pending", "branch-open", info
    level = _level_kind(core)
    if level == "alt-branch":
        return "plain-alt-branch", level, info
    if level == "alt-opener":
        return "plain-alt-opener", level, info
    if level == "match-branch":
        return "plain-match-branch", level, info
    if level == "match-opener":
        return "plain-match-opener", level, info
    parts = _split_top_level_seq(core)
    if parts and len(parts) >= 2:
        last = _level_kind(parts[-1])
        if any(_plain_alt_onward(part) for part in parts[:-1]):
            info["plain_alt_part"] = True
        if last in ("alt-branch", "match-branch") and all(
                _plain_tactic_segment(part) or _plain_alt_onward(part)
                for part in parts[:-1]):
            return "seq-branch-parent", last, info
        if last == "alt-opener" and all(
                _plain_tactic_segment(part) or _plain_alt_onward(part)
                for part in parts[:-1]):
            return "outer-opener", last, info
    head = _TACTIC_ALT_RE.match(core)
    if head and core[head.end():].lstrip().startswith("|"):
        segbody = core[head.end():].lstrip()[1:]
        parts = _split_top_level_seq(segbody)
        if parts and _level_kind(parts[-1]) == "alt-opener" and all(
                _plain_tactic_segment(part) or _plain_alt_onward(part)
                for part in parts[:-1]):
            return "outer-opener", "altseg-alt-opener", info
    return None, None, info

def _tactic_prefix(prefix: str) -> bool:
    tail = prefix.lstrip()
    while True:
        lead = _TACTIC_LEAD_RE.match(tail)
        tail = tail[lead.end():]
        scope = _TACTIC_SCOPE_RE.match(tail)
        if not scope:
            break
        tail = tail[scope.end():]
    if not tail:
        return True
    case_body, is_case = _strip_case_chain(tail)
    if is_case and not _alt_seg_strip_leads(case_body):
        # A case header leaving only bullet or wrapper leads
        # (`case h => ·`) puts the `apply?` itself in tactic
        # position.
        return True
    if _TACTIC_MATCH_RE.match(tail) and tail.rstrip().endswith("=>"):
        return True
    if _TACTIC_ALT_RE.match(tail) and tail.rstrip().endswith("|"):
        return True
    if _plain_alt_walk(tail) == (True, ""):
        # An alternative chain ending at a wrapper head (`first |
        # try`) leaves its tactic body to the `apply?` itself.
        return True
    parts = _split_top_level_seq(tail)
    if parts and len(parts) >= 2 and _plain_alt_walk(parts[-1].strip()) == (True, "") and all(
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            for part in parts[:-1]):
        # A sequenced plain alternative chain ending at a bare bar or
        # wrapper head (`omega; first | rfl |`) fills its last
        # alternative with the `apply?` itself.
        return True
    if parts and len(parts) >= 2 and all(
            _plain_tactic_segment(part) or _plain_alt_onward(part)
            for part in parts[:-1]):
        last_body, last_case = _strip_case_chain(
            _alt_seg_strip_leads(parts[-1].strip()))
        if last_case and not _alt_seg_strip_leads(last_body):
            # A sequenced `case` header (`simp; case h =>`) leaves
            # its tactic to the `apply?` itself, as a bare header
            # does.
            return True
    if re.search(r"\blet\b", tail) and not tail.startswith("let "):
        # A `let` behind a header or branch arrow (`case h => let f
        # := fun x =>`) is a term body, not a branch pattern.
        return False
    # A sequenced alt-carried match whose branch body sequences into
    # another alt-carried match (`simp; first | match g with | _ =>
    # simp; first | match h with | _ =>`) puts a bare `apply?` in that
    # branch in tactic position.
    if _branch_seq_alt_carried_kind(tail) == "branch" and tail.rstrip().endswith("=>"):
        return True
    # A separator inside a term (e.g. `exact (let x := y; apply?)`)
    # is not a tactic separator.
    if not tail.rstrip().endswith((";", "<;>")):
        return False
    if re.search(r"\blet\b", tail) and not tail.startswith("let "):
        return False
    brackets: list[str] = []
    for ch in tail:
        if ch in _OPEN_BRACKETS:
            brackets.append(_OPEN_BRACKETS[ch])
        elif brackets and ch == brackets[-1]:
            brackets.pop()
    return not brackets


def _apply_tactic_position(code: str, start: int) -> bool:
    """Recognize inline and indented entries in proofs and tactic quotations."""
    line_start = code.rfind("\n", 0, start) + 1
    prefix = code[line_start:start]
    if any(_tactic_prefix(prefix[m.end():])
           or _level_kind(prefix[m.end():].strip()) == "alt-branch"
           for m in _TACTIC_START_RE.finditer(prefix)):
        # A tactic start carrying a plain alt-carried branch on the
        # same line (`by first | match h with | _ =>`) puts the
        # branch's `apply?` in tactic position; an `exact`-led
        # parenthesized chain is not an alt-branch level and stays
        # refused.
        return True
    indent = len(prefix) - len(prefix.lstrip())
    alternative = prefix.lstrip().startswith("|")
    match_branch = alternative and "=>" in prefix
    owed_alt_head = False
    seg_branch_provisional = False
    if alternative and match_branch:
        # An alternative line whose segment sequences through a
        # branch-sequenced alt-carried chain (`| simp; first | match g
        # with | _ => simp; first | match h with | _ =>`) owes the
        # enclosing alternative head above it.
        owed_alt_head = (
            _branch_seq_segment_body_kind(prefix.lstrip()[1:]) == "branch")
        if not owed_alt_head and (
                _pending_kind(prefix.lstrip()[1:])
                or _wrapper_pending_kind(prefix.lstrip()[1:])):
            # An alternative segment whose branch body sequences with
            # its separator or wrapper pending (`| first | match g
            # with | _ => first | simp;`) owes the enclosing
            # alternative head above it.
            owed_alt_head = True
        if not owed_alt_head and (
                _alt_branch_prefix_kind(prefix.lstrip()[1:]) == "alt-branch"):
            # A plain alt-carried segment branch carrying the
            # `apply?` owes the alternative head above it.
            owed_alt_head = True
            seg_branch_provisional = True
        if not owed_alt_head and (
                _level_kind(prefix.lstrip()[1:]) == "match-branch"):
            # A segment carrying a plain match-family branch
            # (`| match h with | _ =>`, `| cases h with | inl x =>`)
            # owes the enclosing alternative head above it; a plain
            # match opener above it discharges it instead.
            owed_alt_head = True
            seg_branch_provisional = True
        if not owed_alt_head:
            case_body, is_case = _strip_case_chain(
                _alt_seg_strip_leads(prefix.lstrip()[1:].strip()))
            case_body = _alt_seg_strip_leads(case_body)
            if is_case and not re.match(
                    r"(?:exact|refine)\b", case_body) and not re.search(
                    r"\blet\b", case_body):
                # A segment carrying a `case`/`next` header
                # (`| case h => apply?`, `| case h => first | omega
                # |`) puts its body in tactic position under the
                # enclosing alternative head, exactly as a segment
                # match branch does; a term body stays refused.
                body_core = case_body.rstrip()
                if body_core.endswith("<;>"):
                    body_core = body_core[:-3].rstrip()
                elif body_core.endswith(";"):
                    body_core = body_core[:-1].rstrip()
                body_parts = _split_top_level_seq(body_core)
                if (not body_core
                        or _level_kind(body_core) in (
                            "alt-branch", "match-branch")
                        or _plain_alt_walk(body_core) == (True, "")
                        or (body_parts is not None and all(
                            not part.strip()
                            or _plain_tactic_segment(part)
                            or _plain_alt_onward(part)
                            for part in body_parts))):
                    owed_alt_head = True
                    seg_branch_provisional = True
        if not owed_alt_head:
            seg_arrow = _top_level_arrow(prefix.lstrip()[1:])
            if seg_arrow >= 0:
                seg_body = prefix.lstrip()[1:][seg_arrow + 2:]
                body_parts = _split_top_level_seq(seg_body)
                if body_parts and len(body_parts) >= 2 and _plain_alt_walk(
                        body_parts[-1].strip()) == (True, "") and all(
                        _plain_tactic_segment(part) or _plain_alt_onward(part)
                        for part in body_parts[:-1]):
                    # A segment branch body sequencing into a plain
                    # alternative chain (`| match h with | _ =>
                    # omega; first | rfl |`) owes the alternative
                    # head above it.
                    owed_alt_head = True
                    seg_branch_provisional = True
    # A branch line whose body is itself a match branch (`| _ => simp;
    # first | match h with | _ => apply?`) owes the opener of the
    # branch it sits in, above it.
    owed_outer_opener = False
    owed_outer_source = None
    apply_term_body = False
    if alternative and match_branch:
        seg = prefix.lstrip()[1:]
        arrow = _top_level_arrow(seg)
        branch_body = seg[arrow + 2:] if arrow >= 0 else ""
        term_body, _term_case = _strip_case_chain(
            _alt_seg_strip_leads(branch_body.strip()))
        term_body = _alt_seg_strip_leads(term_body)
        raw_body = branch_body.strip().lstrip("(").strip()
        if (re.match(r"(?:exact|refine|let)\b", term_body)
                or re.match(r"(?:fun|match)\b", raw_body)) \
                and _split_top_level_seq(branch_body.strip()) is None:
            # The branch body is a term still open at the
            # `apply?` (`| _ => exact (fun x => apply?`): the
            # `apply?` sits in term position however the branch
            # structure above it discharges.
            apply_term_body = True
        if branch_body.strip() and (
                _branch_seq_segment_body_kind(seg) != "branch") and (
                _alt_branch_prefix_kind(seg) != "alt-branch") and (
                _alt_branch_prefix_kind(branch_body) is not None
                or _level_kind(branch_body.strip()) == "match-branch"):
            owed_outer_opener = True
            owed_outer_source = "apply"
    if alternative:
        prefix = prefix.lstrip()[1:]
        if match_branch:
            prefix = prefix.rsplit("=>", 1)[1]
    new_gate_kind = None
    owed_case_header = False
    case_continuation = ""
    if not _tactic_prefix(prefix):
        # A prefix ending at an alt-carried or sequenced match branch
        # (`first | match h with | _ =>`, `simp; first | match h
        # with | _ =>`) is in tactic position only when the walk
        # crosses a parent the older walks refuse, so the walk below
        # discharges it only after crossing such a parent.
        new_gate_kind = _alt_branch_prefix_kind(prefix)
        if new_gate_kind is None and _header_continuation(prefix):
            # A prefix completing a `case` header split across
            # lines (`x => apply?` under `case h`) is in tactic
            # position only once the walk rejoins it to its header
            # line above.
            new_gate_kind = "case-header-pending"
            owed_case_header = True
            case_continuation = prefix.strip()
        if new_gate_kind is None:
            return False
    # A plain alt-carried branch prefix on the `apply?` line itself
    # (`first | match h with | _ =>`, behind bullet/wrapper leads)
    # discharges at the tactic start that opened the block even
    # when no parent line intervenes; an `exact`-led parenthesized
    # chain is not an alt-branch level and stays refused.
    plain_alt_branch = (
        new_gate_kind == "alt-branch"
        and _level_kind(prefix.strip()) == "alt-branch")
    line_end = line_start - 1
    crossed_chain_opener = False
    crossed_chain_branch = False
    crossed_new = False
    crossed_outer = False
    crossed_plain_opener = False
    crossed_provisional = seg_branch_provisional
    crossed_seq_branch_parent = False
    plain_pending_segment = False
    plain_pending_line = False
    branch_opener_segment = False
    branch_pending_segment = False
    owed_segment_opener = False
    owed_outer_equal = False
    apply_alone = not prefix.strip()
    while line_end >= 0:
        line_start = code.rfind("\n", 0, line_end) + 1
        line = code[line_start:line_end]
        line_end = line_start - 1
        body = line.strip()
        if not body:
            continue
        parent_indent = len(line) - len(line.lstrip())
        if parent_indent > indent:
            if _header_continuation(body) and not re.match(
                    r"(?:case'?|next)\b", _alt_seg_strip_leads(body)) \
                    and not _TACTIC_START_RE.search(body) and not re.match(
                        r"(?:macro|theorem|lemma|def|instance|abbrev|"
                        r"structure|class|inductive|syntax|elab)\b",
                        _alt_seg_strip_leads(body)):
                # A completion line deeper than the `apply?` (its
                # sequenced body dedents back) still joins the split
                # header above it.
                if owed_case_header:
                    case_continuation = body + " " + case_continuation
                else:
                    owed_case_header = True
                    case_continuation = body
                    if new_gate_kind is None:
                        new_gate_kind = "case-header-pending"
            elif owed_case_header and _binder_only_line(body):
                # A binder-only line deeper than the `apply?` joins
                # the split header it sits inside.
                case_continuation = body + " " + case_continuation
            continue
        opener = _TACTIC_MATCH_RE if match_branch else _TACTIC_ALT_RE
        if opener.match(_alt_seg_strip_leads(body)):
            alternative = False
            if owed_alt_head and crossed_provisional and match_branch:
                # A plain match opener discharges the segment branch
                # that owed it (`match g with` above a segment
                # carrying `match h with | _ =>`).
                owed_alt_head = False
                crossed_new = True
        chain_kind = _branch_seq_alt_carried_kind(body)
        segment_kind = None
        if body.startswith("|"):
            segment_kind = _branch_seq_segment_body_kind(body[1:])
        if match_branch and chain_kind == "opener":
            # A parent line opening the whole branch-sequenced chain
            # whose branch carries this `apply?`; only the tactic
            # start above it still has to discharge the chain.
            crossed_chain_opener = True
        if match_branch and segment_kind == "opener":
            # An alternative segment line opening the chain; the
            # enclosing alternative head above it still has to
            # discharge the chain.
            crossed_chain_opener = True
            owed_alt_head = True
        if not alternative and not match_branch and chain_kind == "branch":
            crossed_chain_branch = True
        if alternative and not match_branch and not owed_alt_head \
                and _alt_head_line(body):
            _head_body, _head_case = _strip_case_chain(
                _alt_seg_strip_leads(body))
            if _head_case:
                # A case-led alternative head (`case h => first`)
                # above a segment `apply?` discharges it as a plain
                # head does; the case header makes the parent new.
                alternative = False
                crossed_chain_opener = True
                crossed_new = True
        if owed_alt_head and _alt_head_line(body):
            owed_alt_head = False
            crossed_chain_opener = True
            if branch_opener_segment:
                # The alternative head is the structure a
                # branch-carrying nested opener owes.
                crossed_new = True
            if owed_outer_opener and owed_outer_source == "apply":
                # The alternative head discharges the outer opener a
                # segment branch body owed it (`| match h with | _ =>
                # first | match i with | _ =>` under `first`).
                owed_outer_opener = False
                owed_outer_source = None
                crossed_outer = True
            if crossed_provisional:
                crossed_new = True
            alternative = False
            if owed_segment_opener:
                owed_segment_opener = False
                crossed_outer = True
                owed_outer_opener = False
                owed_outer_source = None
        pcat, psub, pinfo = _parent_line_info(body)
        if pcat == "segment-opener" and psub == "branch-opener":
            # A branch segment carrying a nested opener (`| _ =>
            # match h with`) passes only provisionally: an
            # alternative, case, bullet, wrapper, or quotation
            # opener above it must still discharge it, and a
            # plain match opener above it stays with the sibling
            # nested-opener walk. A term body on the `apply?`
            # branch line is never discharged by it.
            if not apply_term_body:
                owed_alt_head = True
                branch_opener_segment = True
                if match_branch:
                    owed_segment_opener = True
        elif pcat == "segment-opener":
            # An alternative segment carrying a match opener (`|
            # match g with`) owes the enclosing alternative head. A
            # segment opener under a branch-carrying line or
            # discharging the opener owed by the `apply?` branch
            # line stays with the alt-segment sibling walk.
            if match_branch and owed_outer_source != "branch":
                if owed_outer_source is None:
                    crossed_new = True
                else:
                    crossed_provisional = True
                owed_segment_opener = True
                owed_alt_head = True
            if plain_pending_segment:
                # A segment opener above a plain pending segment is
                # the branch structure its chain needs.
                owed_alt_head = True
                crossed_new = True
            if branch_pending_segment:
                # A segment opener above a branch-pending segment
                # is the alternative structure its branch needs.
                owed_alt_head = True
                crossed_new = True
            if not match_branch and psub == "alt-opener":
                # A segment alternative head above a plain segment
                # `apply?` (`| first` over `| apply?`) owes the
                # enclosing alternative head above it.
                owed_alt_head = True
                crossed_new = True
        elif pcat == "segment-pending":
            # An alternative segment whose branch body sequences
            # with its separator pending owes the enclosing
            # alternative head. A plain pending segment (`| simp;`)
            # counts only when the chain above it carries branch
            # structure; on its own it stays refused.
            if psub == "branch-pending" and alternative:
                pass
            elif psub == "plain-pending-nl" and alternative:
                # A plain segment above a segment `apply?` is a
                # sibling alternative, not its pending parent.
                pass
            else:
                owed_alt_head = True
            if psub == "plain-pending":
                plain_pending_segment = True
            elif psub == "plain-pending-nl" and not alternative:
                plain_pending_segment = True
            elif psub == "branch-pending":
                # A branch segment whose body sequences onward
                # counts only when an opener carrying alternative,
                # case, bullet, wrapper, or quotation structure
                # sits above it; a plain match opener above it
                # stays with the sibling continuation walk. A
                # branch segment above an `apply?` on its own
                # branch line is a sibling branch, not a parent,
                # so it leaves the walk untouched.
                if not alternative:
                    branch_pending_segment = True
            else:
                crossed_new = True
        elif pcat == "segment-branch":
            if plain_pending_segment:
                # The branch-carrying segment above a plain pending
                # segment is the branch structure its chain needs.
                owed_alt_head = True
                crossed_new = True
            if psub in ("seq-alt-branch", "seq-match-branch",
                        "branchseq-match-branch") or new_gate_kind is not None \
                    or crossed_new:
                owed_alt_head = True
                crossed_new = True
            elif psub == "alt-branch":
                # A plain alt-carried segment branch owes the
                # alternative head above it.
                owed_alt_head = True
                crossed_provisional = True
        elif pcat == "plain-alt-branch":
            # A plain alt-carried branch parent (`first | match g
            # with | _ =>`) is new under a bullet or wrapper lead, or
            # under a sequenced inner prefix; a case-led parent stays
            # with the sequenced alt-carried sibling walk.
            if pinfo["bullet"] or pinfo["wrapper"] or (
                    not pinfo["case"] and new_gate_kind is not None) or (
                    crossed_seq_branch_parent and apply_alone):
                crossed_new = True
            if _case_empty_branch_body(body):
                # A branch body that is an empty case header
                # (`first | match g with | _ => case h x =>`)
                # leaves its body to the following line, as a bare
                # case header does.
                crossed_new = True
        elif pcat == "plain-alt-opener":
            crossed_plain_opener = True
            if branch_pending_segment or branch_opener_segment:
                # An alt-carried opener above a branch-pending
                # segment is the alternative structure its branch
                # needs.
                crossed_new = True
            if branch_opener_segment and owed_alt_head:
                # The alt-carried opener discharges the head a
                # branch-carrying nested opener owed it.
                owed_alt_head = False
                crossed_outer = True
            if pinfo["bullet"] or pinfo["wrapper"]:
                crossed_new = True
            # A case-led opener discharging an owed outer opener is
            # new; on its own it stays with the plain alt-carried
            # sibling walk.
            if pinfo["case"] and owed_outer_opener:
                crossed_new = True
            if owed_outer_opener:
                owed_outer_opener = False
                owed_outer_source = None
                crossed_outer = True
        elif pcat == "plain-match-opener":
            # A plain match opener discharges the opener owed by
            # the `apply?` branch line itself, and the opener a
            # branch-carrying line at the inner branch's own indent
            # owes it; a case-led opener discharging a
            # branch-carrying line is new. A branch-carrying line
            # above a deeper inner branch under a plain opener
            # stays with the alt-segment sibling walk.
            if owed_outer_opener and (
                    owed_outer_source == "apply"
                    or (owed_outer_source == "branch" and (
                        owed_outer_equal or pinfo["case"]))):
                if owed_outer_source == "branch" and pinfo["case"]:
                    crossed_new = True
                owed_outer_opener = False
                owed_outer_source = None
                owed_outer_equal = False
                crossed_outer = True
            if (branch_pending_segment or branch_opener_segment) and (
                    pinfo["bullet"] or pinfo["wrapper"] or pinfo["case"]):
                # A case-, bullet-, or wrapper-led match opener
                # above a branch-pending segment carries the
                # structure its branch needs; a plain match opener
                # alone stays with the sibling continuation walk.
                crossed_new = True
                if branch_opener_segment and owed_alt_head:
                    owed_alt_head = False
                    crossed_outer = True
        elif pcat == "seq-branch-parent":
            crossed_seq_branch_parent = True
            # A sequenced plain match branch parent is new only
            # against a sequenced alt-carried inner prefix or an
            # inner branch line. A sequenced alt-carried branch
            # parent is new only against a plain alt-carried or
            # sequenced plain match inner prefix; against a
            # sequenced alt-carried inner prefix it stays with its
            # sibling walk.
            if psub == "match-branch" and (
                    new_gate_kind == "seq-alt-branch" or alternative):
                crossed_new = True
            if psub == "alt-branch" and not pinfo["case"] and (
                    new_gate_kind in ("alt-branch", "seq-match-branch",
                                      "branchseq-match-branch")):
                crossed_new = True
        elif pcat == "plain-match-branch":
            if new_gate_kind is not None:
                crossed_new = True
        elif pcat in ("seq-pending", "wrapper-pending", "wrapper-case"):
            crossed_new = True
        elif pcat == "case-header-completion":
            # A continuation line (`x =>`, `x => simp;`) owes the
            # split header above it; discharge waits for that header.
            if owed_case_header:
                case_continuation = pinfo["continuation"] + " " + case_continuation
            else:
                owed_case_header = True
                case_continuation = pinfo["continuation"]
                if new_gate_kind is None:
                    new_gate_kind = "case-header-pending"
        elif pcat is None and plain_pending_line and pinfo.get("case") \
                and not _alt_seg_strip_leads(
                    _strip_case_chain(_alt_seg_strip_leads(body))[0]):
            # A case header whose body is still empty (`case h x
            # =>`) above a pending line leaves that line as its
            # body, so the pending line's discharge is new.
            crossed_new = True
        elif pcat is None and owed_case_header and _binder_only_line(body):
            # A binder-only line (`x`, `: P`) between a completion
            # below and its split header above joins that header;
            # discharge still requires the header line itself.
            case_continuation = body.strip() + " " + case_continuation
        elif pcat == "quot-opener":
            # A quotation opening alternatives carries the segments
            # below it; the head they owe discharges at its tactic
            # start above, as a plain alternative head does. A
            # segment chain below it that crossed a new parent
            # (a branch segment carrying a nested opener, a
            # branch-pending segment) owes its head to this
            # quotation opener itself.
            crossed_new = True
            crossed_chain_opener = True
            if owed_alt_head and (owed_segment_opener
                                  or branch_pending_segment
                                  or branch_opener_segment
                                  or plain_pending_segment
                                  or plain_pending_line):
                owed_alt_head = False
                owed_segment_opener = False
                crossed_outer = True
        elif pcat == "case-header-pending":
            if not owed_case_header:
                # An incomplete header with no completion below it
                # leaves what follows outside tactic position.
                return False
            joined = pinfo["header_core"] + " " + case_continuation
            if not _case_joined_ok(joined, apply_alone):
                return False
            owed_case_header = False
            crossed_new = True
            if _alt_head_line(joined):
                owed_alt_head = False
                crossed_chain_opener = True
                alternative = False
        elif pcat == "segment-case-header-pending":
            if not owed_case_header:
                return False
            joined_seg = pinfo["seg_core"] + " " + case_continuation
            if not _segment_case_joined_ok(joined_seg, apply_alone):
                return False
            owed_case_header = False
            crossed_new = True
            owed_alt_head = True
        elif pcat == "branch-carrying-opener":
            # A branch line carrying an alt-carried opener (`| _ =>
            # simp; first | match h with`) owes its outer opener;
            # at the inner branch's own indent the sequenced sibling
            # walk already crosses it.
            owed_outer_opener = True
            owed_outer_source = "branch"
            owed_outer_equal = parent_indent == indent
            if parent_indent < indent:
                crossed_new = True
        elif pcat == "outer-opener":
            # An alt-segment outer opener discharging the opener
            # owed by the `apply?` branch line is new; a sequenced
            # outer opener there stays with its sibling walk.
            if psub == "altseg-alt-opener" and owed_outer_source == "apply":
                crossed_new = True
            if owed_outer_opener:
                owed_outer_opener = False
                owed_outer_source = None
                crossed_outer = True
            if pinfo["bullet"] or pinfo["wrapper"]:
                crossed_new = True
            if psub == "alt-opener":
                crossed_plain_opener = True
            if pinfo.get("plain_alt_part"):
                crossed_new = True
        if alternative and not owed_case_header:
            for match in _TACTIC_START_RE.finditer(line):
                rest = line[match.end():].strip()
                while True:
                    lead = _TACTIC_LEAD_RE.match(rest)
                    rest = rest[lead.end():]
                    scope = _TACTIC_SCOPE_RE.match(rest)
                    if not scope:
                        break
                    rest = rest[scope.end():]
                if (match_branch and _TACTIC_MATCH_RE.fullmatch(rest)) or (
                        not match_branch and _TACTIC_ALT_RE.fullmatch(rest)):
                    return True
                if crossed_chain_opener and not owed_alt_head \
                        and "tactic" in match.group(0) \
                        and _quot_body_kind(rest, False) == "opener":
                    # A quotation whose branch body opens
                    # alternatives (`(tactic| match g with | _ =>
                    # first` over `| apply?)`) discharges the
                    # segment below it at its tactic start.
                    return True
                if match_branch and (
                        _branch_seq_alt_carried_kind(rest) == "opener"
                        or (crossed_chain_opener and not owed_alt_head
                            and not rest)
                        or (owed_alt_head
                            and _alt_head_line(rest))):
                    return True
                if match_branch and crossed_new and not owed_outer_opener \
                        and not owed_alt_head and not rest and (
                        crossed_outer or crossed_plain_opener):
                    return True
        if parent_indent == indent:
            continue
        for match in _TACTIC_START_RE.finditer(line):
            rest = line[match.end():]
            first_tactic = match.end() + len(rest) - len(rest.lstrip())
            # A prefix admitted only by the alt-branch gate discharges
            # here only after crossing a new parent; without one it
            # stays with the sibling sequenced walks.
            # A sequenced branch prefix (`simp; first | match g with
            # | _ => first | match h with | _ =>`) discharges at the
            # tactic start on its own branch structure, unless a
            # provisional parent above it still owes a new parent.
            seq_gate = new_gate_kind in (
                "seq-alt-branch", "seq-match-branch", "branchseq-match-branch")
            old_discharge_ok = (new_gate_kind is None or crossed_new
                                or seq_gate or plain_alt_branch) \
                and not owed_case_header and not owed_outer_opener and (
                crossed_new or not crossed_provisional) and (
                crossed_new or not plain_pending_segment) and (
                crossed_new or not branch_pending_segment) and (
                crossed_new or not plain_pending_line) and (
                crossed_new or not branch_opener_segment)
            if not alternative and old_discharge_ok and (
                    not rest.strip() or first_tactic <= indent
                    or _TACTIC_BODY_RE.fullmatch(rest.strip())):
                return True
            if not alternative and not owed_case_header and (
                    _branch_seq_alt_carried_kind(rest.strip()) == "branch"):
                return True
            if not alternative and not owed_case_header and crossed_chain_opener and (
                    _TACTIC_ALT_RE.fullmatch(rest.strip())
                    or _branch_seq_alt_carried_kind(rest.strip()) == "opener"):
                return True
            if not alternative and not owed_case_header and crossed_new and not owed_outer_opener \
                    and not owed_alt_head and not rest.strip():
                return True
            if not alternative and not owed_case_header and crossed_new and not owed_outer_opener \
                    and _TACTIC_ALT_RE.fullmatch(rest.strip()):
                return True
            if not alternative and not owed_case_header and new_gate_kind is not None \
                    and "tactic" in match.group(0) and _level_kind(
                    rest.strip()) == "alt-branch":
                # A tactic quotation opening a plain alt-carried
                # branch parent discharges a sequenced inner prefix.
                return True
            if not alternative and not owed_case_header and new_gate_kind is not None \
                    and "tactic" in match.group(0) and _pending_kind(
                    rest.strip()):
                # A tactic quotation leaving a branch separator
                # pending discharges the continuing inner prefix.
                return True
            if not alternative and not owed_case_header and crossed_new \
                    and "tactic" in match.group(0) and _quot_opened_kind(
                    rest.strip()) == "pending":
                # A tactic quotation leaving its sequence pending
                # (`(tactic| simp;` over `apply?)`) discharges the
                # continuing inner prefix.
                return True
            if not alternative and not owed_case_header and crossed_new \
                    and crossed_chain_opener and not owed_alt_head \
                    and "tactic" in match.group(0) and _quot_opened_kind(
                    rest.strip()) == "opener":
                # A tactic quotation opening branches (`(tactic|
                # match g with` over a branch segment carrying a
                # nested opener) discharges the segment chain
                # below it at its tactic start.
                return True
        if body.startswith("|") and body.endswith("=>"):
            alternative = match_branch = True
        elif not (_TACTIC_BODY_RE.fullmatch(body) or _TACTIC_CASE_RE.fullmatch(body)
                  or _TACTIC_SCOPE_RE.fullmatch(body) or _TACTIC_MATCH_RE.fullmatch(body)):
            if crossed_chain_branch and chain_kind == "branch":
                pass
            elif crossed_chain_opener and (
                    chain_kind == "opener" or segment_kind == "opener"
                    or _TACTIC_ALT_RE.fullmatch(body)):
                pass
            elif crossed_new and pcat in (
                    "plain-alt-branch", "plain-alt-opener", "segment-opener",
                    "segment-branch", "segment-pending", "seq-pending",
                    "wrapper-pending", "branch-carrying-opener",
                    "outer-opener", "wrapper-case", "plain-match-branch",
                    "seq-branch-parent", "case-header-pending",
                    "segment-case-header-pending", "quot-opener"):
                pass
            elif pcat == "case-header-completion" and owed_case_header:
                # A continuation line passes provisionally; discharge
                # still requires its header line above.
                pass
            elif pcat in ("plain-alt-branch", "seq-branch-parent",
                          "plain-match-branch"):
                # A provisional branch parent passes, but discharge
                # still requires a new parent above it.
                crossed_provisional = True
                if pcat == "seq-branch-parent":
                    crossed_seq_branch_parent = True
                pass
            elif pcat == "plain-alt-opener" and crossed_plain_opener:
                pass
            elif pcat == "plain-match-opener" and (
                    crossed_outer or crossed_new):
                pass
            elif crossed_provisional and body.startswith("|") and \
                    _plain_tactic_segment(body[1:]):
                pass
            elif pcat == "outer-opener" and crossed_outer:
                pass
            elif plain_pending_segment and pcat == "segment-pending":
                # A plain pending segment passes provisionally;
                # discharge still requires branch structure above it.
                pass
            elif branch_pending_segment and pcat == "segment-pending":
                # A branch-pending segment passes provisionally;
                # discharge still requires an opener carrying
                # alternative, case, bullet, wrapper, or quotation
                # structure above it.
                pass
            elif branch_opener_segment and pcat == "segment-opener":
                # A branch-carrying nested opener passes
                # provisionally; discharge still requires an
                # opener carrying alternative, case, bullet,
                # wrapper, or quotation structure above it.
                pass
            elif pcat is None and _plain_pending_line(body):
                # A plain tactic line sequencing onward (`simp;`
                # between a case-empty header and the `apply?`)
                # passes provisionally; discharge still requires
                # a new parent above it.
                plain_pending_line = True
                pass
            else:
                return False
        indent = parent_indent
    return False


def library_search_admit_tokens(text: str, mask: list[bool]) -> list[tuple[int, str]]:
    """Live collection-mode `exact?` and potentially admitting `apply?` tactics."""
    quoted = _quoted_spans(text, mask)
    code: str | None = None
    hits: list[tuple[int, str]] = []
    for match in _LIBSEARCH_RE.finditer(text):
        start = match.start()
        if mask[start] or _in_span(start, quoted):
            continue
        if start > 0 and (text[start - 1] == "." or text[start - 1] == "«"
                          or _ID_REST_RE.fullmatch(text[start - 1])):
            continue
        end = match.end()
        if end < len(text) and _ID_REST_RE.fullmatch(text[end]):
            continue
        # `exact?%` is a term elaborator. It logs an error instead of admitting silently.
        if match.group(0) == "exact?" and end < len(text) and text[end] == "%":
            continue
        tactic = match.group(0)
        if tactic == "apply?":
            if code is None:
                live = [" " if masked and ch != "\n" else ch for ch, masked in zip(text, mask)]
                for left, right in quoted:
                    live[left:right] = ["\n" if ch == "\n" else " " for ch in live[left:right]]
                code = "".join(live)
            admitting = _apply_tactic_position(code, start)
        else:
            admitting = _config_may_enable_all(text, mask, end)
        if admitting:
            hits.append((start, tactic))
    return hits


def census(root: Path) -> list[dict]:
    # A missing source tree must not read as "zero holes": `rglob` on a
    # nonexistent directory yields nothing, so a mistyped --root would pass
    # the --fail-on-holes CI gate (and report every baseline entry retired).
    if not (root / "ArkLib").is_dir():
        raise FileNotFoundError(
            f"no ArkLib source tree under {root} (expected {root / 'ArkLib'})"
        )
    rows: list[dict] = []
    files: list[Path] = []
    visited: set[Path] = set()
    for directory, dirnames, filenames in os.walk(
            root / "ArkLib", followlinks=True):
        resolved = Path(directory).resolve()
        if resolved in visited:
            dirnames[:] = []
            continue
        visited.add(resolved)
        if Path(directory) == root / "ArkLib":
            dirnames[:] = [name for name in dirnames if name != "Tests"]
        dirnames.sort(
            key=lambda name: (Path(directory, name).is_symlink(), name))
        files.extend(Path(directory) / name for name in filenames
                     if name.endswith(".lean"))
    for f in sorted(files):
        text = f.read_text(encoding="utf-8", errors="replace")
        mask = strip_comments_map(text)
        decls: list[tuple[int, str, str | None]] = []  # (line_no, kind, name)
        for m in DECL_RE.finditer(text):
            kind = " ".join((m.group(1) or m.group(3)).split())
            if mask[m.start(1) if m.group(1) else m.start(3)]:
                continue  # a header inside a comment or literal declares nothing
            name = m.group(2) or _optional_decl_name(text, mask, m.end(), kind)
            decls.append((text.count("\n", 0, m.start()), kind, name))
        # A plain `sorry`/`admit` keyword inside a `«...»` quoted identifier
        # is a name, not a hole (the library-search tokens already exclude
        # quoted spans the same way); an unterminated `«` yields no span, so
        # nothing is hidden. Quoting only turns a keyword into an identifier:
        # `«sorryAx»` IS `sorryAx` and `«mkSorry»` IS `mkSorry`, so the axiom
        # and the sorry-building API stay holes inside guillemets.
        quoted = _quoted_spans(text, mask)
        # A quotable keyword directly after a dot is a qualified or field
        # reference (`Foo.sorry`, `s.sorry`), and after a backtick it is a
        # name literal (`` `sorry ``): neither elaborates an axiom. The
        # dot must be adjacent — `Foo . sorry` is not a qualified name.
        matches = [(m.start(1), m.group(1)) for m in TOKEN_RE.finditer(text)
                   if m.group(1) not in QUOTABLE_KEYWORDS
                   or (not _in_span(m.start(1), quoted)
                       and (m.start(1) == 0
                            or text[m.start(1) - 1] not in ".`"))]
        matches += [(m.start(1), m.group(1)) for m in SORRY_API_RE.finditer(text)
                    if not mask[m.start(1)]]
        matches += library_search_admit_tokens(text, mask)
        for start, token in sorted(matches):
            line_no = text.count("\n", 0, start)
            in_comment = mask[start]
            decl = None
            for dline, kind, name in reversed(decls):
                if dline <= line_no:
                    decl = f"{kind} {name}" if name else kind
                    break
            rows.append(
                {
                    "file": f.relative_to(root).as_posix(),
                    "line": line_no + 1,
                    "offset": start,
                    "token": token,
                    "kind": "doc" if in_comment else "hole",
                    "decl": decl or "<file-level>",
                }
            )
    return rows


def summarize(rows: list[dict]) -> dict:
    holes = [r for r in rows if r["kind"] == "hole"]
    return {
        "total_tokens": len(rows),
        "holes": len(holes),
        "doc_mentions": len(rows) - len(holes),
        "files_with_holes": len({r["file"] for r in holes}),
        "decls_with_holes": len({(r["file"], r["decl"]) for r in holes}),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=Path("."), help="ArkLib checkout root")
    ap.add_argument("--out", type=Path, help="write census JSON here")
    ap.add_argument(
        "--fail-on-holes",
        action="store_true",
        help="exit 1 if any live sorry/admit hole exists (CI gate)",
    )
    ap.add_argument(
        "--baseline",
        type=Path,
        default=Path("scripts/sorry_baseline.json"),
        help="JSON list of {file, decl} holes inherited from upstream syncs; "
        "baselined holes report but do not fail the gate. Ratchet: any hole "
        "not in the baseline still fails, and retired entries are reported "
        "so the baseline can only shrink.",
    )
    args = ap.parse_args()

    baseline: set[tuple[str, str]] = set()
    entries: list[dict] = []
    provenance = None
    if (args.baseline.exists() or args.baseline.is_symlink()) and not args.baseline.is_file():
        ap.error(f"sorry baseline must be a regular file: {args.baseline}")
    if args.baseline.is_file():
        try:
            data = json.loads(args.baseline.read_text())
        except (OSError, ValueError, RecursionError) as error:
            ap.error(f"cannot read sorry baseline {args.baseline}: {error}")
        entries = data.get("holes") if isinstance(data, dict) else None
        if not isinstance(entries, list) or not all(
                isinstance(entry, dict)
                and isinstance(entry.get("file"), str) and entry["file"].strip()
                and isinstance(entry.get("decl"), str) and entry["decl"].strip()
                for entry in entries):
            ap.error(
                f"sorry baseline {args.baseline} must be an object with a "
                '"holes" list of {"file", "decl"} entries')
        # Inherited debt applies only to the exact upstream blob. Adding a hole
        # to an already listed declaration changes its file digest and fails.
        from forbidden_tokens import InheritedSourcePolicy
        provenance = InheritedSourcePolicy(args.root.expanduser())
        baseline = {(e["file"], e["decl"]) for e in entries}

    if args.out:
        try:
            if args.out.resolve() == args.baseline.resolve():
                ap.error("--out would overwrite the sorry baseline")
            if (args.out.is_symlink() or args.out.suffix.casefold() == ".lean"
                    or (args.out.exists() and (
                        not args.out.is_file() or args.out.stat().st_nlink > 1))):
                ap.error(f"--out must be an unlinked report file: {args.out}")
        except (OSError, RuntimeError) as error:
            ap.error(f"cannot check --out: {error}")
    try:
        rows = census(args.root.expanduser())
    except FileNotFoundError as error:
        ap.error(str(error))
    out = {"summary": summarize(rows), "rows": rows}
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(out, indent=1))
        print(f"wrote {args.out}")
    print(json.dumps(out["summary"], indent=2))

    holes = [r for r in rows if r["kind"] == "hole"]
    def inherited(row: dict) -> bool:
        if provenance is None:
            return False
        path = args.root.expanduser() / row["file"]
        return any((entry["file"], entry["decl"]) == (row["file"], row["decl"])
                   and (provenance.matches_upstream_file(
                       path, entry.get("sha256"), data.get("revision"), data.get("repository"))
                        or provenance.matches_adapted_upstream_hole(
                            path, row, entry, data.get("revision"), data.get("repository")))
                   for entry in entries)
    baselined = [row for row in holes if inherited(row)]
    new_holes = [row for row in holes if row not in baselined]
    retired = baseline - {(r["file"], r["decl"]) for r in holes}
    if baselined:
        print(
            f"\n{len(baselined)} baselined upstream-inherited hole(s) "
            f"in {len({(r['file'], r['decl']) for r in baselined})} decl(s) "
            f"(tracked in {args.baseline}; see the issue referenced there)",
            file=sys.stderr,
        )
    if retired:
        print(
            f"{len(retired)} baseline entr(ies) no longer have holes — "
            f"remove them from {args.baseline}:",
            file=sys.stderr,
        )
        for f, d in sorted(retired):
            print(f"  {f}: {d}", file=sys.stderr)
    if new_holes:
        print(f"\n{len(new_holes)} NEW live hole(s):", file=sys.stderr)
        for r in new_holes:
            print(f"  {r['file']}:{r['line']}: {r['token']} in {r['decl']}", file=sys.stderr)
        if args.fail_on_holes:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
