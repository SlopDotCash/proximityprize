"""validate.sh must answer --help / unknown flags without a git checkout."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class ValidateArgsOutsideRepo(unittest.TestCase):
    def run_validate(self, *args):
        with tempfile.TemporaryDirectory(prefix="validate-sh-test-") as directory:
            root = Path(directory)
            script = root / "validate.sh"
            shutil.copy2(Path(__file__).resolve().parents[1] / "validate.sh", script)
            # A bogus GIT_DIR makes any git invocation fail, standing in for
            # running outside a checkout (where `git rev-parse` exits 128).
            env = {**os.environ, "GIT_DIR": str(root / "no-such-git-dir")}
            return subprocess.run(
                ["bash", str(script), *args], capture_output=True, text=True,
                cwd=root, env=env, check=False,
            )

    def test_help_prints_usage_and_exits_zero(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_validate(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("Usage: ./scripts/validate.sh", result.stdout)

    def test_unknown_flag_is_named_and_exits_one(self):
        result = self.run_validate("--bogus")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("ERROR: Unknown flag: --bogus", result.stderr)
        self.assertIn("Usage: ./scripts/validate.sh", result.stderr)


if __name__ == "__main__":
    unittest.main()
