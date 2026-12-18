"""The PolyFun checkers must load from the pinned in-repo packages dir."""
import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]


def load_checker(name, filename):
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class PolyfunPackagesDirTests(unittest.TestCase):
    def run_checker(self, filename, mode):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            root = base / "repo"
            root.mkdir()
            outside = base / "outside"
            scripts = outside / "PolyFun/scripts"
            scripts.mkdir(parents=True)
            (scripts / "polyfun_scripts.py").write_text(
                "MARKER = 'outside'\n", encoding="utf-8")
            (root / "lake-manifest.json").write_text(json.dumps(
                {"packagesDir": "../outside" if mode == "relative" else str(outside)}), encoding="utf-8")
            module = load_checker(filename.replace("-", "_").removesuffix(".py"), filename)
            module.ROOT = root
            sys.modules.pop("polyfun_scripts", None)
            try:
                with self.assertRaises(SystemExit):
                    module.polyfun_scripts()
            finally:
                sys.modules.pop("polyfun_scripts", None)
                if str(scripts) in sys.path:
                    sys.path.remove(str(scripts))

    def test_relative_escape_rejected(self):
        for filename in ("check-kernel-bypass.py", "check-writing.py"):
            with self.subTest(filename=filename):
                self.run_checker(filename, "relative")

    def test_symlinked_module_file_rejected(self):
        for filename in ("check-kernel-bypass.py", "check-writing.py"):
            with self.subTest(filename=filename):
                with tempfile.TemporaryDirectory() as directory:
                    base = Path(directory)
                    root = base / "repo"
                    scripts = root / ".lake/packages/PolyFun/scripts"
                    scripts.mkdir(parents=True)
                    outside = base / "outside.py"
                    outside.write_text("MARKER = 'outside'\n", encoding="utf-8")
                    try:
                        (scripts / "polyfun_scripts.py").symlink_to(outside)
                    except OSError:
                        self.skipTest("symlinks unavailable")
                    (root / "lake-manifest.json").write_text(json.dumps(
                        {"packagesDir": ".lake/packages"}), encoding="utf-8")
                    module = load_checker(
                        filename.replace("-", "_").removesuffix(".py"), filename)
                    module.ROOT = root
                    sys.modules.pop("polyfun_scripts", None)
                    try:
                        with self.assertRaises(SystemExit):
                            module.polyfun_scripts()
                    finally:
                        sys.modules.pop("polyfun_scripts", None)
                        if str(scripts) in sys.path:
                            sys.path.remove(str(scripts))

    def test_absolute_escape_rejected(self):
        for filename in ("check-kernel-bypass.py", "check-writing.py"):
            with self.subTest(filename=filename):
                self.run_checker(filename, "absolute")


if __name__ == "__main__":
    unittest.main()
