"""Abbreviated long options must not silently select a warning-log gate option."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-warning-log.py"


class CheckWarningLogAbbreviationTests(unittest.TestCase):
    def run_log(self, *args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "warning: ArkLib/Foo.lean:1:1: declaration uses sorry\n",
                encoding="utf-8",
            )
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(log), *args],
                capture_output=True, text=True,
            )

    def test_abbreviated_options_are_rejected(self):
        # Before allow_abbrev=False, argparse prefix matching read
        # --path as --path-prefix, --exclude as --exclude-substring
        # (which could excuse the warning entirely), --source as
        # --source-inventory, --lab as --label and --h as --help.
        for args in (
            ("--path", "ArkLib/"),
            ("--exclude", "sorry"),
            ("--source", "inventory.json"),
            ("--lab", "sorry warnings"),
            ("--h",),
            ("--he",),
        ):
            with self.subTest(args=args):
                result = self.run_log(*args)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_documented_spellings_still_parse(self):
        self.assertEqual(self.run_log("--exclude-substring", "sorry").returncode, 0)
        self.assertEqual(self.run_log("--path-prefix", "ArkLib/").returncode, 1)
        self.assertEqual(self.run_log("--help").returncode, 0)


if __name__ == "__main__":
    unittest.main()
