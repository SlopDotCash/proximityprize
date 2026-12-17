"""A symlinked PolyFun module must not escape scripts/check-writing.py.

The wrapper refuses a ``packagesDir`` that resolves outside the
repository, but resolving the scripts directory does not resolve a
symlinked ``polyfun_scripts.py`` inside it. Such a symlink is
committable in the PolyFun checkout Lake fetches, and importing it ran
code from outside the repository past that check.
"""
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-writing.py"
DRIVER = """
import importlib.util
import pathlib
import sys

spec = importlib.util.spec_from_file_location(
    "check_writing", pathlib.Path(sys.argv[1]))
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
print(module.polyfun_scripts().MARKER)
"""


class CheckWritingSymlinkedModuleTests(unittest.TestCase):
    def stage(self, root):
        (root / "scripts").mkdir(parents=True)
        script = root / "scripts" / "check-writing.py"
        shutil.copyfile(SCRIPT, script)
        (root / "lake-manifest.json").write_text(
            json.dumps({"packagesDir": ".lake/packages"}), encoding="utf-8")
        scripts = root / ".lake" / "packages" / "PolyFun" / "scripts"
        scripts.mkdir(parents=True)
        return script, scripts

    def run_driver(self, script):
        return subprocess.run(
            [sys.executable, "-c", DRIVER, str(script)],
            capture_output=True, text=True)

    def test_symlinked_module_outside_repository_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            root = base / "repo"
            script, scripts = self.stage(root)
            outside = base / "outside.py"
            outside.write_text('MARKER = "outside"\n', encoding="utf-8")
            try:
                (scripts / "polyfun_scripts.py").symlink_to(outside)
            except OSError as error:
                self.skipTest(f"symlinks unavailable: {error}")

            result = self.run_driver(script)

            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertNotIn("outside\n", result.stdout)
            self.assertIn("resolves outside", result.stdout + result.stderr)

    def test_regular_module_inside_scripts_still_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "repo"
            script, scripts = self.stage(root)
            (scripts / "polyfun_scripts.py").write_text(
                'MARKER = "inside"\n', encoding="utf-8")

            result = self.run_driver(script)

            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertEqual(result.stdout.strip(), "inside")


if __name__ == "__main__":
    unittest.main()
