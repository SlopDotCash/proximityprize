#!/usr/bin/env python3
"""Quarantine broken Git packages from a restored CI Lake cache before Lake runs."""
from collections.abc import Sequence
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def git_output(package: Path, *args: str) -> str | None:
    result = subprocess.run(['git', '-C', str(package), *args],
                            capture_output=True, text=True, encoding="utf-8")
    return result.stdout.strip() if result.returncode == 0 else None


def repair(root: Path) -> list[str]:
    manifest_path = root / 'lake-manifest.json'
    if not manifest_path.is_file():
        # A missing manifest means there is no cache to repair, but a
        # directory, FIFO, or dangling symlink at that path is a broken
        # checkout, not an absent one: returning [] would report a clean
        # repair and leave Lake to fail on the path (or block reading a
        # FIFO). Fail closed like the packagesDir check below.
        if manifest_path.exists() or manifest_path.is_symlink():
            raise ValueError('Invalid lake-manifest.json: not a regular file')
        return []
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError) as error:
        # ValueError covers JSONDecodeError and UnicodeDecodeError.
        # A deeply nested manifest raises RecursionError from the JSON
        # decoder instead; it is the same malformed-manifest failure
        # and must fail closed cleanly, not as a traceback.
        raise ValueError(f'Invalid lake-manifest.json: {error}') from error
    if not isinstance(manifest, dict) or not isinstance(manifest.get('packages'), list):
        raise ValueError('Invalid lake-manifest.json: expected an object with a "packages" list')

    # Validate every entry before moving the first package. An invalid later
    # name must not leave the caller with a partially quarantined cache.
    git_names = []
    for entry in manifest['packages']:
        if not isinstance(entry, dict) or not all(
                isinstance(entry.get(key), str) and entry[key] for key in ('type', 'name')):
            raise ValueError('Invalid lake-manifest.json: packages need a type and name')
        if entry['type'] == 'git':
            # The manifest pins each git package to a revision (`rev`).
            # A restored cache from an older manifest can hold a healthy
            # checkout at the wrong revision; checking only that HEAD is
            # some commit reported it as repaired-clean and left Lake to
            # build against (or fail on) a revision the manifest does
            # not pin. Validate the pin's shape here, with the names,
            # so a malformed one cannot leave a half-quarantined cache.
            rev = entry.get('rev')
            if rev is not None and not (isinstance(rev, str) and rev):
                raise ValueError(f'Invalid package revision: {rev!r}')
            raw_name = entry['name']
            name = raw_name.removeprefix('«').removesuffix('»')
            if (raw_name.startswith('«') != raw_name.endswith('»')
                    or '«' in name or '»' in name or not name
                    or '\x00' in name or Path(name).name != name
                    or name in ('.', '..')):
                raise ValueError(f'Invalid package name: {raw_name!r}')
            git_names.append((name, rev))
    packages_dir = manifest.get('packagesDir', '.lake/packages')
    parts = Path(packages_dir).parts if isinstance(packages_dir, str) else ()
    if (not parts or '\x00' in packages_dir
            or Path(packages_dir).is_absolute() or '..' in parts
            or set(parts) == {'.'}):
        raise ValueError(f'Invalid packagesDir: {packages_dir!r}')
    packages = root / packages_dir
    # A missing packages directory is just an unpopulated cache, but a
    # restored cache can leave a regular file or a dangling symlink at
    # that path -- or at a component above it, such as `.lake` itself,
    # where both exists() and is_symlink() on the full path are False.
    # Returning [] there reports a clean repair while the broken path
    # stays in place for Lake to fail on, so walk the components and
    # fail closed on any that exists but is not a directory.
    cursor = root
    for part in parts:
        if part == '.':
            continue
        cursor = cursor / part
        if cursor.is_dir():
            continue
        if cursor.exists() or cursor.is_symlink():
            raise ValueError(
                f'Invalid packagesDir: {packages_dir!r} exists but is not a directory')
        return []
    # The lexical check above cannot see a symlinked component (a restored
    # cache holding `.lake` as a link elsewhere); quarantine must never
    # move directories outside the checkout it was asked to repair.
    if not packages.resolve().is_relative_to(root.resolve()):
        raise ValueError(f'Invalid packagesDir: {packages_dir!r} resolves outside the root')
    repaired = []
    quarantine = None
    for name, rev in git_names:
        package = packages / name
        # exists() is False for a dangling symlink, but the path is still
        # taken: left in place it blocks Lake's fetch of the package.
        if not package.exists() and not package.is_symlink():
            continue
        # Without its own .git, Git can accidentally resolve the parent checkout.
        own_git = (package / '.git').exists()
        top = git_output(package, 'rev-parse', '--show-toplevel') if own_git else None
        head = git_output(package, 'rev-parse', '--verify', 'HEAD^{commit}') if top else None
        if not package.is_symlink() and top \
                and Path(top).resolve() == package.resolve() and head \
                and (rev is None or head.casefold() == rev.casefold()):
            continue
        if quarantine is None:
            quarantine = Path(tempfile.mkdtemp(prefix='lake-cache-quarantine-'))
        shutil.move(str(package), str(quarantine / name))
        print(f'Quarantined broken cached package {name}: {quarantine / name}', flush=True)
        repaired.append(name)
    print(f'Lake cache Git check: {len(repaired)} broken package(s) quarantined.', flush=True)
    return repaired


def main(argv: Sequence[str] = ()) -> int:
    args = list(argv)
    if args:
        # No arguments are defined; refuse them instead of silently dropping
        # a mistyped flag (including --dry-run/--help) and quarantining
        # cached packages anyway.
        print('Usage: python3 scripts/repair-lake-cache.py', file=sys.stderr)
        return 2
    try:
        repair(Path(__file__).resolve().parents[1])
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
