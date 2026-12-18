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


def research_imports(text: str) -> list[tuple[int, str]]:
    if "Research" not in text:
        return []
    # Code in at least one reading of the file's string literals (all of the
    # text if the lexer gives up, which can only add findings).
    live, _exhausted = lean_lexer.live_text(text)
    return [(number, module) for number, module in lean_lexer.import_tokens(live)
            if RESEARCH_MODULE.match(module)]


def production_sources(root: Path) -> list[Path]:
    """Canonical and extension sources, excluding research and acceptance clients."""
    sources = []
    visited = set()
    walk_errors = []
    # os.walk ignores scandir errors by default: an unreadable
    # subdirectory would be skipped silently, so production modules
    # under it (research imports included) were never audited while
    # the check reported the boundary passed. Record the error and
    # fail closed below instead.
    for directory, dirnames, filenames in os.walk(
            root / 'ArkLib', followlinks=True,
            onerror=walk_errors.append):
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
    if walk_errors:
        raise OSError(
            'cannot walk production sources: '
            + '; '.join(str(error) for error in walk_errors))
    umbrella = root / 'ArkLib.lean'
    return sorted(sources + ([umbrella] if umbrella.is_file() else []))


def research_aliases(root: Path, sources: list[Path] | None = None) -> list[str]:
    """Production paths that alias research sources through a link.

    A link can expose a research module without a research import.
    The source walk follows directory links and checks file identities.
    Also report the directory link itself, even when its target has been
    visited through another path. An empty directory can still be an alias.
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
    try:
        sources = production_sources(root)
    except OSError as error:
        print(f'Research import boundary failed: {error}.')
        return 1
    if not sources:
        # No production sources means the library tree is not where this
        # checker expects it (renamed, or run against the wrong tree);
        # passing would report a boundary that was never audited.
        print('Research import boundary failed: no production sources '
              f'found under {root}.', file=sys.stderr)
        return 1
    failures = research_aliases(root, sources)
    for path in sources:
        if not path.is_file():
            failures.append(
                f'{path.relative_to(root).as_posix()}: production source '
                'is not a regular file')
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as error:
            failures.append(
                f'{path.relative_to(root).as_posix()}: unreadable production '
                f'source ({error})')
            continue
        failures.extend(f'{path.relative_to(root).as_posix()}:{line}: forbidden import {module}'
                        for line, module in research_imports(text))
    if failures:
        print('\n'.join(failures))
        return 1
    print('Research import boundary passed: production does not import ArkLib.Research.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
