#!/usr/bin/env python3
"""A symlinked polyfun_scripts.py must not be imported as the pinned copy.

check-writing.py and check-kernel-bypass.py verify that the PolyFun
scripts directory resolves inside the repository, then import
polyfun_scripts from it. The directory check does not cover the module
file: a symlink at PolyFun/scripts/polyfun_scripts.py pointing outside
the checkout passed both checks and ran unpinned code.
"""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


def load(name):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class PolyfunScriptsSymlinkTests(unittest.TestCase):
    def fixture(self, tmp):
        root = Path(tmp) / "repo"
        scripts = root / ".lake" / "packages" / "PolyFun" / "scripts"
        scripts.mkdir(parents=True)
        (root / "lake-manifest.json").write_text(
            json.dumps({"packagesDir": ".lake/packages"}), encoding="utf-8")
        return root, scripts

    def tearDown(self):
        sys.modules.pop("polyfun_scripts", None)

    def test_symlinked_module_outside_repo_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = self.fixture(tmp)
            outside = Path(tmp) / "outside.py"
            outside.write_text("MARKER = 'outside'\n", encoding="utf-8")
            (scripts / "polyfun_scripts.py").symlink_to(outside)
            for name in ("check-writing", "check-kernel-bypass"):
                module = load(name.replace("-", "_") + "_under_test")
                module.ROOT = root
                with self.assertRaises(SystemExit, msg=name):
                    module.polyfun_scripts()
                self.assertNotIn("polyfun_scripts", sys.modules)

    def test_real_module_inside_repo_still_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, scripts = self.fixture(tmp)
            (scripts / "polyfun_scripts.py").write_text(
                "MARKER = 'pinned'\n", encoding="utf-8")
            module = load("check_writing_under_test")
            module.ROOT = root
            try:
                self.assertEqual(module.polyfun_scripts().MARKER, "pinned")
            finally:
                if str(scripts) in sys.path:
                    sys.path.remove(str(scripts))


if __name__ == "__main__":
    unittest.main()
