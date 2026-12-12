#!/usr/bin/env python3
"""Reject library imports of research modules, including in the library umbrella.

What is live code is decided by the shared Lean lexer (scripts/lean_lexer.py),
the same one the forbidden-token precheck and the sorry census use: comments
and literal string text are blanked, so `/- import Research.X -/` or a string
containing that text is not an import, while a `"` inside a real comment does
not hide a later import line.
"""
import os
from pathlib import Path
import re
import sys
import lean_lexer

# Escaped components have the same meaning. Also reject obsolete research roots.
RESEARCH_MODULE = re.compile(
    r'(?:(?:ArkLib|«ArkLib»)\.)?(?:Research|«Research»)(?:\.|$)')


# A continuation line that starts with one of these is the next command, not
# another module name. `all` is handled separately: it is the optional keyword
# in `import all`, not a module. `attribute`, `export`, `deriving`, `syntax`
# and `macro_rules` head commands whose arguments may name a local module
# (e.g. `attribute [simp] ArkLib.Research.Foo`), and a leading `@[...]` line
# is an attribute, never a module name; without them the walk swallows those
# tokens as imports. `seal`/`unseal` and `include`/`omit` take bare-name
# argument lists, so their lines pass the all-name-token check below and a
# research-qualified name there was reported as a forbidden import. Same
# list as scripts/integration/check_consolidation.py, plus `coinductive`
# and `add_decl_doc` (both already command keywords in
# scripts/forbidden_tokens.py): `coinductive ArkLib.Research.Client where`
# and `add_decl_doc ArkLib.Research.Client "..."` are likewise all-name
# lines once the doc string is blanked, and were reported as imports.
_NEXT_COMMAND = re.compile(
    r'(?:@\[|(?:public|meta|import|open|namespace|end|section|theorem|lemma|def|axiom|'
    r'opaque|abbrev|noncomputable|private|protected|instance|example|inductive|'
    r'structure|class|coinductive|mutual|variable|variables|universe|universes|prelude|module|set_option|#|'
    r'attribute|export|deriving|syntax|macro_rules|scoped|local|notation|notation3|macro|elab|elab_rules|infixl|infixr|infix|prefix|postfix|initialize|builtin_initialize|'
    r'unsafe|partial|nonrec|alias|declare_syntax_cat|simproc|seal|unseal|include|omit|add_decl_doc)\b)')
# A line is still part of an import list only when every token on it is a
# Lean name (a possibly qualified module name, e.g. `ArkLib.Foo` or
# `«Research».Secret`); anything else ends the list.
_MODULE_TOKEN = re.compile(lean_lexer.NAME)
_IMPORT_LINE = re.compile(
    r'[ \t]*(?:(?:public|meta)[ \t]+)*import(?:[ \t]+all(?=\s|$))?[ \t]*(.*)$')


def research_imports(text: str) -> list[tuple[int, str]]:
    if "Research" not in text:
        return []
    # Code in at least one reading of the file's string literals (all of the
    # text if the lexer gives up, which can only add findings).
    # Lean's import grammar is `public? meta? "import " all? ident`: the symbol
    # consumes the newline, so module names may sit on the following lines.
    # A same-line extra token is still reported; that is outside the grammar
    # and must not hide a research module.
    live, _exhausted = lean_lexer.live_text(text)
    lines = live.splitlines()
    found = []
    for index, line in enumerate(lines):
        match = _IMPORT_LINE.match(line)
        if not match:
            continue
        tokens = [(index + 1, module) for module in match.group(1).split()]
        # The import command takes a list of modules, and the symbol
        # consumes the newline, so module names may sit on the lines after
        # the `import` line too -- not only when the first line named none.
        tokens.extend(_import_continuation(lines, index + 1))
        found.extend((number, module) for number, module in tokens
                     if RESEARCH_MODULE.match(module))
    return found


def _import_continuation(lines: list[str], start: int) -> list[tuple[int, str]]:
    """Module tokens on the lines after an `import` line.

    Blank lines and comment-only lines are trivia in Lean, so module names
    may follow them (as may the `all` keyword); keep skipping them until a
    line with a token or the next command. The import command takes a list
    of modules, so a research module may also sit on a later line even when
    the `import` line already named one. Only lines whose every token is a
    Lean name can still be part of the list, so a line that is not a list of
    module names (e.g. `x := 1`) ends the walk instead of being swallowed.
    """
    modules: list[tuple[int, str]] = []
    cursor = start
    while cursor < len(lines):
        stripped = lines[cursor].strip()
        if not stripped:
            cursor += 1
            continue
        if _NEXT_COMMAND.match(stripped):
            break
        tokens = stripped.split()
        if tokens and tokens[0] == 'all':
            tokens = tokens[1:]
        if not all(_MODULE_TOKEN.fullmatch(token) for token in tokens):
            break
        modules.extend((cursor + 1, module) for module in tokens)
        cursor += 1
    return modules


def production_sources(root: Path) -> list[Path]:
    """Canonical and extension sources, excluding research and acceptance clients."""
    sources = []
    visited = set()
    for directory, dirnames, filenames in os.walk(
            root / 'ArkLib', followlinks=True):
        resolved = Path(directory).resolve()
        if resolved in visited:
            dirnames[:] = []
            continue
        visited.add(resolved)
        if Path(directory) == root / 'ArkLib':
            dirnames[:] = [name for name in dirnames
                           if name not in ('Research', 'Tests')]
        sources.extend(Path(directory) / name for name in filenames
                       if name.endswith('.lean'))
    umbrella = root / 'ArkLib.lean'
    return sorted(sources + ([umbrella] if umbrella.is_file() else []))


def research_aliases(root: Path, sources: list[Path] | None = None) -> list[str]:
    """Production paths that alias research sources through a link.

    A production module symlinked to a research file contains no research
    import for the scan above to reject, and a production directory
    symlinked into ``ArkLib/Research`` is not enumerated by
    ``production_sources`` at all (``rglob`` does not descend into it), yet
    Lean resolves both as ordinary production modules.
    """
    research = (root / 'ArkLib' / 'Research').resolve()
    root_resolved = root.resolve()
    aliases = []
    # A hard link aliases just as a symlink does, with no link for the
    # check below to see: a production file sharing a research file's
    # inode carries the research content under a production name.
    research_inodes = {}
    research_dir = root / 'ArkLib' / 'Research'
    if research_dir.is_dir():
        for path in sorted(research_dir.rglob('*.lean')):
            if path.is_file() and not path.is_symlink():
                stat = path.stat()
                research_inodes.setdefault(
                    (stat.st_dev, stat.st_ino),
                    path.relative_to(root).as_posix())
    candidates = list(sources) if sources is not None else production_sources(root)
    for path in candidates:
        # Follow a production file symlink when comparing inodes. Its
        # target may be a hard link outside the research directory.
        if not path.is_file():
            continue
        stat = path.stat()
        shown = research_inodes.get((stat.st_dev, stat.st_ino))
        if shown is not None:
            aliases.append(
                f'{path.relative_to(root).as_posix()}: production path '
                f'aliases research source {shown}')
    library = root / 'ArkLib'
    if library.is_dir():
        for path in sorted(library.rglob('*')):
            if path.is_symlink() and path.is_dir():
                candidates.append(path)
    for path in candidates:
        if not path.is_symlink():
            continue
        relative = path.relative_to(root).as_posix()
        if relative in ('ArkLib/Research', 'ArkLib/Tests') or relative.startswith(
                ('ArkLib/Research/', 'ArkLib/Tests/')):
            continue
        resolved = path.resolve()
        if resolved == research or research in resolved.parents:
            # The research root itself may be a symlink out of the repo, so
            # the resolved target need not have a repo-relative spelling.
            try:
                shown = resolved.relative_to(root_resolved).as_posix()
            except ValueError:
                shown = resolved.as_posix()
            aliases.append(
                f'{relative}: production path aliases research source {shown}')
    return sorted(set(aliases))


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args:
        # No arguments are defined; refuse them instead of silently dropping
        # a mistyped flag (including --help) and running the check anyway,
        # which would report a pass for a command that never asked for one.
        print("Usage: python3 scripts/check-research-boundary.py", file=sys.stderr)
        return 2
    root = Path(__file__).resolve().parents[1]
    sources = production_sources(root)
    if not sources:
        # No production sources means the library tree is not where this
        # checker expects it (renamed, or run against the wrong tree);
        # passing would report a boundary that was never audited.
        print('Research import boundary failed: no production sources '
              f'found under {root}.', file=sys.stderr)
        return 1
    failures = research_aliases(root, sources)
    for path in sources:
        failures.extend(f'{path.relative_to(root).as_posix()}:{line}: forbidden import {module}'
                        for line, module in research_imports(path.read_text(encoding="utf-8")))
    if failures:
        print('\n'.join(failures))
        return 1
    print('Research import boundary passed: production does not import ArkLib.Research.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
