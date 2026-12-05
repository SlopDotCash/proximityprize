"""An empty exclusion must not silently excuse every warning."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).parents[1] / "check-warning-log.py"


class CheckWarningLogTests(unittest.TestCase):
    def run_log(self, *args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("warning: ArkLib/Foo.lean:1:1: declaration uses sorry\n", encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *args],
                capture_output=True, text=True,
            )

    def test_empty_exclude_substring_is_a_usage_error(self):
        result = self.run_log("--exclude-substring", "")
        self.assertEqual(result.returncode, 2)
        self.assertIn("must not be empty", result.stderr)

    def test_warning_still_fails_without_exclusion(self):
        self.assertEqual(self.run_log().returncode, 1)


if __name__ == "__main__":
    unittest.main()
