"""validate.sh --help must not silently drop later arguments.

The flag loop exited 0 as soon as it saw ``-h``/``--help``, so
``validate.sh --help --bogus`` reported success for an invalid command
line while ``validate.sh --bogus --help`` correctly failed.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class ValidateHelp(unittest.TestCase):
    def run_validate(self, root, *args):
        scripts = root / "scripts"
        scripts.mkdir(parents=True, exist_ok=True)
        shutil.copy2(SCRIPTS / "validate.sh", scripts / "validate.sh")
        return subprocess.run(["bash", "scripts/validate.sh", *args],
                              cwd=root, capture_output=True, text=True)

    def test_help_alone_still_prints_usage(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_validate(Path(directory), "--help")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("Usage:", result.stdout)

    def test_unknown_flag_after_help_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_validate(Path(directory), "--help", "--bogus")
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("Unknown flag: --bogus", result.stderr)


if __name__ == "__main__":
    unittest.main()
