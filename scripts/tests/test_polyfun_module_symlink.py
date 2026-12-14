#!/usr/bin/env python3
"""The PolyFun checkers must not import a module symlinked out of the repo.

The packagesDir guard resolves the ``PolyFun/scripts`` directory, but
``polyfun_scripts.py`` inside an in-repo directory can itself be a
symlink to a file outside the repository: ``is_file()`` follows it and
the import then executes that outside file instead of the pinned
in-repo PolyFun copy.
"""
import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
CHECKERS = ("check-kernel-bypass.py", "check-writing.py")


def load_checker(name, filename):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class PolyfunModuleSymlinkTests(unittest.TestCase):
    def prepare(self, base, filename, *, symlink):
        root = base / "repo"
        scripts = root / ".lake/packages/PolyFun/scripts"
        scripts.mkdir(parents=True)
        (root / "lake-manifest.json").write_text(
            json.dumps({"packagesDir": ".lake/packages"}), encoding="utf-8")
        if symlink:
            outside = base / "outside_polyfun_scripts.py"
            outside.write_text("MARKER = 'outside'\n", encoding="utf-8")
            try:
                (scripts / "polyfun_scripts.py").symlink_to(outside)
            except OSError as error:
                self.skipTest(f"cannot create symlink: {error}")
        else:
            (scripts / "polyfun_scripts.py").write_text(
                "MARKER = 'inside'\n", encoding="utf-8")
        module = load_checker(
            filename.replace("-", "_").removesuffix(".py") + "_symlink_case",
            filename)
        module.ROOT = root
        return module, scripts

    def run_case(self, filename, *, symlink):
        with tempfile.TemporaryDirectory() as directory:
            module, scripts = self.prepare(
                Path(directory), filename, symlink=symlink)
            sys.modules.pop("polyfun_scripts", None)
            try:
                if symlink:
                    with self.assertRaises(SystemExit):
                        module.polyfun_scripts()
                    self.assertNotIn("polyfun_scripts", sys.modules)
                else:
                    loaded = module.polyfun_scripts()
                    self.assertEqual(loaded.MARKER, "inside")
            finally:
                sys.modules.pop("polyfun_scripts", None)
                if str(scripts) in sys.path:
                    sys.path.remove(str(scripts))

    def test_symlinked_module_outside_repository_rejected(self):
        for filename in CHECKERS:
            with self.subTest(filename=filename):
                self.run_case(filename, symlink=True)

    def test_regular_in_repository_module_still_loads(self):
        for filename in CHECKERS:
            with self.subTest(filename=filename):
                self.run_case(filename, symlink=False)


if __name__ == "__main__":
    unittest.main()
