"""The no-argument wrapper scripts must not silently ignore arguments.

`scripts/build-project.sh --help` used to start a full `lake build`, and
`scripts/update-lib.sh --help` used to regenerate the library surfaces,
because neither wrapper looked at "$@" at all. A mistyped flag was dropped
the same way. Both wrappers take no arguments, so any argument is a usage
error (exit 2) and must not run the wrapped command.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class WrapperArguments(unittest.TestCase):
    def fixture(self, directory: str) -> Path:
        root = Path(directory)
        scripts = root / "scripts"
        scripts.mkdir(parents=True)
        for name in ("build-project.sh", "update-lib.sh"):
            shutil.copy2(SCRIPTS / name, scripts / name)
        # Stubs record that the wrapped command ran, without building or
        # regenerating anything.
        lake = scripts / "lake-locked.sh"
        lake.write_text("#!/usr/bin/env bash\ntouch lake-ran\n", encoding="utf-8")
        lake.chmod(0o755)
        surfaces = scripts / "update-library-surfaces.py"
        surfaces.write_text("open('surfaces-ran', 'w').close()\n", encoding="utf-8")
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        return root

    def run_wrapper(self, root: Path, name: str, *args: str):
        return subprocess.run(
            ["bash", f"scripts/{name}", *args], cwd=root,
            capture_output=True, text=True)

    def test_build_project_refuses_arguments_without_building(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.fixture(directory)
            for args in (("--help",), ("--bogus",), ("extra",)):
                result = self.run_wrapper(root, "build-project.sh", *args)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn("Usage:", result.stderr)
                self.assertFalse((root / "lake-ran").exists())

    def test_update_lib_refuses_arguments_without_regenerating(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.fixture(directory)
            for args in (("--help",), ("--bogus",), ("extra",)):
                result = self.run_wrapper(root, "update-lib.sh", *args)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn("Usage:", result.stderr)
                self.assertFalse((root / "surfaces-ran").exists())

    def test_wrappers_still_run_without_arguments(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.fixture(directory)
            result = self.run_wrapper(root, "build-project.sh")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertTrue((root / "lake-ran").exists())
            result = self.run_wrapper(root, "update-lib.sh")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertTrue((root / "surfaces-ran").exists())


if __name__ == "__main__":
    unittest.main()
