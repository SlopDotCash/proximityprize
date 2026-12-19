#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Reject Lean code in ArkLib that adds declarations without the kernel checking them.

This runs PolyFun's `check-kernel-bypass.py` on every `.lean` file that ArkLib tracks, from the
PolyFun revision that `lake-manifest.json` pins. A declaration added with `debug.skipKernelTC`
set, or through the kernel's unchecked entry points, depends on no axiom, so
`lake exe axiomsweep --check` reports it as clean. Run with `--help` for the options.
"""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent


def polyfun_scripts():
    """Import PolyFun's `polyfun_scripts.py` from ArkLib's copy of PolyFun."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages_dir = manifest.get("packagesDir", ".lake/packages") \
        if isinstance(manifest, dict) else None
    if not isinstance(packages_dir, str) or not packages_dir \
            or Path(packages_dir).is_absolute() \
            or ".." in Path(packages_dir).parts:
        sys.exit(f"check-kernel-bypass.py: invalid packagesDir in lake-manifest.json: "
                 f"{packages_dir!r}")
    scripts = ROOT / packages_dir / "PolyFun" / "scripts"
    if not scripts.resolve().is_relative_to(ROOT.resolve()):
        sys.exit(f"check-kernel-bypass.py: packagesDir resolves outside the repository: "
                 f"{packages_dir!r}")
    # The directory check above does not cover the module file itself: a
    # symlinked polyfun_scripts.py inside an in-repo scripts directory can
    # import code from elsewhere in or outside the checkout, not the PolyFun
    # revision lake-manifest.json pins.
    module = scripts / "polyfun_scripts.py"
    if not module.resolve().is_relative_to(scripts.resolve()):
        sys.exit(f"check-kernel-bypass.py: polyfun_scripts.py resolves outside the PolyFun "
                 f"scripts directory: {module}")
    if not module.is_file():
        sys.exit(f"check-kernel-bypass.py: {scripts / 'polyfun_scripts.py'} does not exist. Run "
                 "`lake env true` to fetch the PolyFun revision that lake-manifest.json pins.")
    if str(scripts) not in sys.path:
        sys.path.insert(0, str(scripts))
    import polyfun_scripts
    return polyfun_scripts


if __name__ == "__main__":
    shared = polyfun_scripts()
    shared.run(lambda: shared.kernel_bypass_checker(ROOT).main(sys.argv, ROOT))
