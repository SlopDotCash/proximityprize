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
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages = root / manifest.get('packagesDir', '.lake/packages')
    if not packages.is_dir():
        return []
    repaired = []
    quarantine = None
    for entry in manifest['packages']:
        if entry['type'] != 'git':
            continue
        name = entry['name'].removeprefix('«').removesuffix('»')
        if Path(name).name != name or name in ('.', '..'):
            raise ValueError(f'Invalid package name: {name}')
        package = packages / name
        if not package.exists():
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
