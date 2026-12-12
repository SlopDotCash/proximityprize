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
        return []
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        # ValueError covers JSONDecodeError and UnicodeDecodeError.
        raise ValueError(f'Invalid lake-manifest.json: {error}') from error
    if not isinstance(manifest, dict) \
            or not isinstance(manifest.get('packages'), list) \
            or not all(isinstance(entry, dict) and 'type' in entry
                       and 'name' in entry
                       for entry in manifest['packages']):
        # A wrong-shape manifest is a broken cache like an invalid
        # packagesDir below: fail closed with ValueError instead of an
        # AttributeError/KeyError/TypeError traceback.
        raise ValueError('Invalid lake-manifest.json: expected an object '
                         'with a "packages" list of {type, name} objects')
    packages_dir = manifest.get('packagesDir', '.lake/packages')
    parts = Path(packages_dir).parts if isinstance(packages_dir, str) else ()
    if not parts or Path(packages_dir).is_absolute() or '..' in parts or set(parts) == {'.'}:
        raise ValueError(f'Invalid packagesDir: {packages_dir!r}')
    packages = root / packages_dir
    if not packages.is_dir():
        # A missing packages directory is just an unpopulated cache, but a
        # restored cache can leave a regular file or a dangling symlink at
        # that path. Returning [] there reports a clean repair while the
        # broken path stays in place for Lake to fail on, so fail closed
        # like the invalid-packagesDir checks above.
        if packages.exists() or packages.is_symlink():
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
    for entry in manifest['packages']:
        if entry['type'] != 'git':
            continue
        raw_name = entry['name']
        name = raw_name.removeprefix('«').removesuffix('»') if isinstance(raw_name, str) else ''
        if not name or Path(name).name != name or name in ('.', '..'):
            raise ValueError(f'Invalid package name: {name}')
        package = packages / name
        # exists() is False for a dangling symlink, but the path is still
        # taken: left in place it blocks Lake's fetch of the package.
        if not package.exists() and not package.is_symlink():
            continue
        # Without its own .git, Git can accidentally resolve the parent checkout.
        own_git = (package / '.git').exists()
        top = git_output(package, 'rev-parse', '--show-toplevel') if own_git else None
        head = git_output(package, 'rev-parse', '--verify', 'HEAD^{commit}') if top else None
        if top and Path(top).resolve() == package.resolve() and head:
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
    repair(Path(__file__).resolve().parents[1])
    return 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
