#!/usr/bin/env python3
"""Generate the research umbrella from tracked modules; preserve explicit CI exclusions."""
from collections.abc import Sequence
from pathlib import Path
import re
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGET = 'ArkLib/Research/ProximityGap/All.lean'
RESEARCH_LEAN = 'ArkLib/Research/ProximityGap/*.lean'
EXCLUDED = {
    TARGET,
    'ArkLib/Research/ProximityGap/PROXIMITY_PRIZE_WORKBENCH.lean',
    'ArkLib/Research/ProximityGap/Scratch/TmpCheck.lean',
    'ArkLib/Research/ProximityGap/Frontier/_FSMA_SecondMomentPairPartition.lean',
    'ArkLib/Research/ProximityGap/Frontier/_FSMC_ForcedCoreSpread.lean',
    'ArkLib/Research/ProximityGap/Frontier/_P1RateQuarterSharedFreshTripleRefuted.lean',
    'ArkLib/Research/ProximityGap/Frontier/_P1RateQuarterCommonFactorConcreteLocatorAttempt.lean',
}


def git_bytes(root: Path, *args: str) -> bytes:
    return subprocess.check_output(['git', *args], cwd=root)


def untracked_research_lean(root: Path) -> list[str]:
    """Lean files `git ls-files` will not import until they are staged."""
    raw = git_bytes(
        root, 'ls-files', '--others', '--exclude-standard', '-z', '--', RESEARCH_LEAN)
    # Excluded paths (including the generated target itself) are never
    # imported, so an untracked copy must not block regeneration.
    return sorted({path.decode() for path in raw.split(b'\0') if path} - EXCLUDED)


# A path component that is not a plain Lean identifier (a hyphen, a dot, a
# leading digit) or that spells a keyword must be quoted, or the generated
# umbrella does not parse as an import of that module.
_LEAN_KEYWORDS = {
    'abbrev', 'all', 'axiom', 'by', 'class', 'def', 'do', 'else', 'end',
    'example', 'fun', 'if', 'import', 'inductive', 'instance', 'lemma',
    'let', 'match', 'meta', 'module', 'mutual', 'namespace', 'noncomputable',
    'opaque', 'open', 'prelude', 'private', 'protected', 'public', 'section',
    'set_option', 'structure', 'theorem', 'then', 'universe', 'variable',
    'where',
    "attribute", "export", "deriving", "syntax", "macro_rules", "scoped",
    "local", "notation", "notation3", "macro", "elab", "elab_rules",
    "infixl", "infixr", "infix", "prefix", "postfix", "initialize",
    "builtin_initialize", "unsafe", "partial", "nonrec", "alias",
    "declare_syntax_cat", "simproc", "seal", "unseal", "include", "omit",
    "add_decl_doc", "coinductive", "variables", "universes",
    "admit", "at", "break", "catch", "continue", "extends", "finally",
    "for", "forall", "from", "in", "rec", "repeat", "return", "sorry",
    "throw", "try", "unless", "until", "while", "with",
    "have", "show", "calc", "suffices",
}
_PLAIN_COMPONENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")


def missing_tracked_research_lean(root: Path) -> list[str]:
    """Tracked non-excluded Lean files deleted from the worktree."""
    paths = git_bytes(root, 'ls-files', '-z', '--', RESEARCH_LEAN).split(b'\0')
    tracked = sorted({path.decode() for path in paths if path} - EXCLUDED)
    return [path for path in tracked if not (root / path).is_file()]


def module_name(path: str) -> str:
    # Lean uses one name component per path component, so a dot inside
    # a filename belongs to its quoted component.
    parts = Path(path).with_suffix('').parts
    return '.'.join(
        part if _PLAIN_COMPONENT.match(part) and part not in _LEAN_KEYWORDS
        else f'«{part}»'
        for part in parts)


def render_umbrella(root: Path) -> str:
    paths = git_bytes(root, 'ls-files', '-z', '--', RESEARCH_LEAN).split(b'\0')
    tracked = sorted({path.decode() for path in paths if path} - EXCLUDED)
    modules = [module_name(path) for path in tracked]
    return ''.join(f'import {module}\n' for module in modules)


def non_utf8_research_lean(root: Path) -> list[bytes]:
    """Tracked or untracked research Lean paths that are not valid UTF-8.

    Such a module cannot be named by an import line in the generated
    umbrella, and decoding its path used to crash the generator with a
    UnicodeDecodeError traceback instead of naming the offending file.
    """
    found = []
    for args in (('ls-files', '-z', '--', RESEARCH_LEAN),
                 ('ls-files', '--others', '--exclude-standard', '-z', '--',
                  RESEARCH_LEAN)):
        for path in git_bytes(root, *args).split(b'\0'):
            if not path:
                continue
            try:
                path.decode()
            except UnicodeDecodeError:
                found.append(path)
    return sorted(set(found))


def unquotable_research_lean(root: Path) -> list[str]:
    """Tracked research Lean paths no import line can name.

    A component containing ``»`` cannot be guillemet-quoted (the quote ends
    at the first ``»``), so quoting it produced ``«Foo»Bar»`` -- an
    umbrella that does not parse -- instead of refusing the file by name,
    as a non-UTF-8 name already is. A line break in a component is the
    same trap: ``«Foo\nBar»`` ends the import line inside the quoted
    name, so the umbrella does not parse either. A file named exactly
    ``.lean`` has an empty module component: ``Path.with_suffix`` treats
    it as a hidden file with no suffix, so `module_name` quoted the whole
    ``.lean`` and the umbrella imported a module whose last
    component is ``.lean``, naming a different file than the tracked one.
    """
    paths = git_bytes(root, 'ls-files', '-z', '--', RESEARCH_LEAN).split(b'\0')
    tracked = sorted({path.decode(errors='replace') for path in paths if path}
                     - EXCLUDED)
    return [path for path in tracked
            if '»' in path or '\n' in path or '\r' in path
            or Path(path).name == '.lean']


def update(root: Path = ROOT) -> int:
    non_utf8 = non_utf8_research_lean(root)
    if non_utf8:
        print('ERROR: Lean files under ArkLib/Research/ProximityGap/ have '
              'names that are not valid UTF-8, so All.lean cannot import '
              'them. Rename them first:', file=sys.stderr)
        for path in non_utf8:
            print(f'  {path!r}', file=sys.stderr)
        return 1
    unquotable = unquotable_research_lean(root)
    if unquotable:
        print('ERROR: Lean files under ArkLib/Research/ProximityGap/ have '
              'names containing » or a line break, or an empty module '
              'component (.lean), which no quoted module component can '
              'spell, so All.lean cannot import them. '
              'Rename them first:',
              file=sys.stderr)
        for path in unquotable:
            print(f'  {path}', file=sys.stderr)
        return 1
    missing = missing_tracked_research_lean(root)
    if missing:
        print('ERROR: Tracked Lean files under ArkLib/Research/ProximityGap/ are missing from the worktree, so All.lean would import deleted modules.', file=sys.stderr)
        print('Remove them from git first, then rerun this script:', file=sys.stderr)
        for path in missing:
            print(f'  git rm {shlex.quote(path)}', file=sys.stderr)
        return 1
    untracked = untracked_research_lean(root)
    if untracked:
        print(
            'ERROR: Untracked Lean files under ArkLib/Research/ProximityGap/ are not '
            'included in All.lean generation.',
            file=sys.stderr)
        print('Stage them first, then rerun this script:', file=sys.stderr)
        for path in untracked:
            print(f'  git add {shlex.quote(path)}', file=sys.stderr)
        return 1
    text = render_umbrella(root)
    if not text:
        # Zero tracked non-excluded modules means the research tree is
        # not where this generator expects it (renamed, or run against
        # the wrong tree); writing the empty umbrella would silently
        # drop every research import from All.lean and still exit 0.
        print('ERROR: No tracked Lean modules under '
              'ArkLib/Research/ProximityGap/ were found, so All.lean '
              'would be generated empty. Refusing to overwrite it.',
              file=sys.stderr)
        return 1
    target = root / TARGET
    # A symlinked or hard-linked All.lean would be written through to its
    # target (which may be a canonical module); a directory or a missing
    # parent crashed with a traceback. Refuse by name before writing.
    if target.is_symlink() or (target.exists() and (
            not target.is_file() or target.stat().st_nlink > 1)) \
            or not target.parent.is_dir() \
            or target.parent.resolve() != root.resolve() / Path(TARGET).parent:
        print(f'ERROR: {TARGET} is not a regular file in an existing '
              'directory; refusing to generate the research umbrella '
              'through it.', file=sys.stderr)
        return 1
    try:
        target.write_text(text)
    except OSError as error:
        print(f'ERROR: cannot write {TARGET}: {error}', file=sys.stderr)
        return 1
    print(f'Generated {TARGET}: {text.count(chr(10))} imports')
    return 0


def main(argv: Sequence[str] = ()) -> int:
    args = list(argv)
    if args:
        # No arguments are defined; refuse them instead of silently dropping
        # a mistyped flag (including --dry-run/--help) and rewriting the
        # generated research umbrella anyway.
        print('Usage: python3 scripts/update-research-lib.py', file=sys.stderr)
        return 2
    return update()


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
