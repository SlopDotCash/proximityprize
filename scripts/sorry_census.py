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
    r"^[ \t]*(?:@\[(?:[^\[\]]|\[(?:[^\[\]]|\[[^\]]*\])*\])*\]\s*)*(?:public\s+|private\s+|protected\s+|noncomputable\s+|partial\s+|scoped\s+|unsafe\s+|nonrec\s+|meta\s+|local\s+)*"
    r"(?:(theorem|lemma|def|abbrev|opaque|structure|class\s+inductive|class|inductive|coinductive|axiom)\s+(" + lean_lexer.NAME + r")"
    r"|(example|instance)" + lean_lexer.ID_END + ")",
    re.MULTILINE,
)
# Lean identifiers may continue with `'`/`!`/`?` and friends (ID_REST), so
# `sorry'` is a different name, not a hole; a trailing `\b` would match inside
# it. The leading guard is Lean's identifier characters, not `\b`: `'`/`!`/`?`
# continue a name (`x'sorry` is one identifier), while a preceding `.` or `«`
# still matches, so qualified or quoted `sorryAx` still counts.
TOKEN_RE = re.compile(
    "(?<![" + lean_lexer.ID_REST + r"])(sorry|admit|sorryAx)"
    + lean_lexer.ID_END
)
# Keywords that a `«...»` quote turns into an ordinary identifier. Every other
# hole target (`sorryAx`, the SORRY_API_RE names) is already an identifier, so
# quoting it changes nothing and it stays a hole.
QUOTABLE_KEYWORDS = frozenset({"sorry", "admit"})
# A metaprogram can close a goal with `sorryAx` through the core API without a
# `sorry` token, e.g. `elab "t" : tactic => do (← getMainGoal).assign (← mkSorry ..)`.
# (`sorryAx` itself is already in TOKEN_RE.)
SORRY_API_RE = re.compile(
    "(?<![" + lean_lexer.ID_REST
    + r"])(mkSorry|mkLabeledSorry|mkSyntheticSorry\w*|admitGoal|elabSorry|evalSorry)"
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


def _alt_carried_walk(segment: str) -> tuple[bool, str | None]:
    """Walk an alt-carried match chain: `first | match g with | _ =>`.

    Returns (True, last_body) when the segment is an alt-carried chain,
    where last_body is the final branch body (None when the chain is a
    bare opener whose branches follow), and (False, None) when it is
    not. A branch body opening with `exact`/`refine` puts the following
    text in term position, so the chain is refused there. Multi-pattern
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
    inner = _alt_seg_strip_leads(rest[1:].lstrip())
    if not _TACTIC_MATCH_RE.match(inner):
        return False, None
    segments = inner.split("|")
    if not _TACTIC_MATCH_RE.fullmatch(_alt_seg_strip_leads(segments[0].strip())):
        return False, None
    if len(segments) == 1:
        return True, None
    in_pattern = True
    last_body: str | None = None
    for index, seg in enumerate(segments[1:], start=1):
        last = index == len(segments) - 1
        arrow = _top_level_arrow(seg)
        if arrow < 0:
            if in_pattern and not last and seg.strip():
                continue
            return False, None
        body = _alt_seg_strip_leads(seg[arrow + 2:].strip())
        if re.match(r"(?:exact|refine)\b", body):
            return False, None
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
    if not is_chain or not last_body or not _plain_tactic_segment(last_body):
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
    if len(parts) < 3:
        return None
    first = _alt_seg_strip_leads(parts[0].strip())
    head = _TACTIC_ALT_RE.match(first)
    if head and first[head.end():].lstrip().startswith("|"):
        outer = first[head.end():].lstrip()[1:]
        if not all(_plain_tactic_segment(seg) for seg in outer.split("|")):
            return None
    elif not _plain_tactic_segment(parts[0]):
        return None
    levels = 0
    sequenced_branch = False
    for part in parts[1:-1]:
        if _plain_tactic_segment(part):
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


def _tactic_prefix(prefix: str) -> bool:
    tail = prefix.lstrip()
    while True:
        lead = _TACTIC_LEAD_RE.match(tail)
        tail = tail[lead.end():]
        scope = _TACTIC_SCOPE_RE.match(tail)
        if not scope:
            break
        tail = tail[scope.end():]
    if not tail or _TACTIC_CASE_RE.fullmatch(tail):
        return True
    if _TACTIC_MATCH_RE.match(tail) and tail.rstrip().endswith("=>"):
        return True
    if _TACTIC_ALT_RE.match(tail) and tail.rstrip().endswith("|"):
        return True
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
    if any(_tactic_prefix(prefix[m.end():]) for m in _TACTIC_START_RE.finditer(prefix)):
        return True
    indent = len(prefix) - len(prefix.lstrip())
    alternative = prefix.lstrip().startswith("|")
    match_branch = alternative and "=>" in prefix
    owed_alt_head = False
    if alternative and match_branch:
        # An alternative line whose segment sequences through a
        # branch-sequenced alt-carried chain (`| simp; first | match g
        # with | _ => simp; first | match h with | _ =>`) owes the
        # enclosing alternative head above it.
        owed_alt_head = (
            _branch_seq_segment_body_kind(prefix.lstrip()[1:]) == "branch")
    if alternative:
        prefix = prefix.lstrip()[1:]
        if match_branch:
            prefix = prefix.rsplit("=>", 1)[1]
    if not _tactic_prefix(prefix):
        return False
    line_end = line_start - 1
    crossed_chain_opener = False
    crossed_chain_branch = False
    while line_end >= 0:
        line_start = code.rfind("\n", 0, line_end) + 1
        line = code[line_start:line_end]
        line_end = line_start - 1
        body = line.strip()
        if not body:
            continue
        parent_indent = len(line) - len(line.lstrip())
        if parent_indent > indent:
            continue
        opener = _TACTIC_MATCH_RE if match_branch else _TACTIC_ALT_RE
        if opener.match(body):
            alternative = False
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
        if owed_alt_head and _TACTIC_ALT_RE.fullmatch(body):
            owed_alt_head = False
            crossed_chain_opener = True
            alternative = False
        if alternative:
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
                if match_branch and (
                        _branch_seq_alt_carried_kind(rest) == "opener"
                        or (crossed_chain_opener and not owed_alt_head
                            and not rest)
                        or (owed_alt_head
                            and _TACTIC_ALT_RE.fullmatch(rest))):
                    return True
        if parent_indent == indent:
            continue
        for match in _TACTIC_START_RE.finditer(line):
            rest = line[match.end():]
            first_tactic = match.end() + len(rest) - len(rest.lstrip())
            if not alternative and (not rest.strip() or first_tactic <= indent
                                    or _TACTIC_BODY_RE.fullmatch(rest.strip())):
                return True
            if not alternative and (
                    _branch_seq_alt_carried_kind(rest.strip()) == "branch"):
                return True
            if not alternative and crossed_chain_opener and (
                    _TACTIC_ALT_RE.fullmatch(rest.strip())
                    or _branch_seq_alt_carried_kind(rest.strip()) == "opener"):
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
                     if name.endswith(".lean")
                     and (Path(directory) / name).is_file())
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
    # allow_abbrev=False: --f/--fail must not be silently accepted as
    # --fail-on-holes (nor --o as --out), or a typo'd flag quietly
    # turns on the CI gate / writes a report unnoticed.
    ap = argparse.ArgumentParser(allow_abbrev=False)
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
