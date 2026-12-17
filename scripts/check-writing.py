#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Report optional wording suggestions for ArkLib prose.

This runs PolyFun's writing checker with ArkLib's settings in `scripts/check-writing.toml`.
Lake checks PolyFun out under `.lake/packages/PolyFun` at the revision that `lake-manifest.json`
pins, and CI checks out PolyFun's scripts there. PolyFun's `scripts/polyfun_scripts.py` checks
that revision and loads the checker. Run `check-writing.py --help` for the options.
"""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent


def polyfun_scripts():
    """Import PolyFun's `polyfun_scripts.py` from ArkLib's copy of PolyFun."""
    def no_duplicate_keys(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate key {key!r}")
            result[key] = value
        return result

    try:
        # Plain json.loads keeps the last duplicate silently, so a manifest
        # spelling "packagesDir" twice imported (and ran) PolyFun's checker
        # from the second tree instead of the pinned one. A missing or
        # malformed manifest likewise tracebacked instead of exiting with
        # the clean refusal every other manifest problem below gets.
        manifest = json.loads(
            (ROOT / "lake-manifest.json").read_text(encoding="utf-8"),
            object_pairs_hook=no_duplicate_keys)
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"check-writing.py: cannot read lake-manifest.json: {error}")
    packages_dir = manifest.get("packagesDir", ".lake/packages") \
        if isinstance(manifest, dict) else None
    if not isinstance(packages_dir, str) or not packages_dir \
            or Path(packages_dir).is_absolute() \
            or ".." in Path(packages_dir).parts:
        sys.exit(f"check-writing.py: invalid packagesDir in lake-manifest.json: "
                 f"{packages_dir!r}")
    scripts = ROOT / packages_dir / "PolyFun" / "scripts"
    if not scripts.resolve().is_relative_to(ROOT.resolve()):
        sys.exit(f"check-writing.py: packagesDir resolves outside the repository: "
                 f"{packages_dir!r}")
    if not (scripts / "polyfun_scripts.py").is_file():
        sys.exit(f"check-writing.py: {scripts / 'polyfun_scripts.py'} does not exist. Run "
                 "`lake env true` to fetch the PolyFun revision that lake-manifest.json pins.")
    if str(scripts) not in sys.path:
        sys.path.insert(0, str(scripts))
    import polyfun_scripts
    return polyfun_scripts


def checker():
    """Return PolyFun's writing checker with ArkLib's settings."""
    return polyfun_scripts().writing_checker(ROOT)


if __name__ == "__main__":
    polyfun_scripts().run(lambda: checker().main(sys.argv))
