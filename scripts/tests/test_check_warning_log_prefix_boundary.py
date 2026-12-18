"""check-warning-log.py --path-prefix matches on a path-component boundary.

The prefix was matched as a raw string, so --path-prefix ArkLib also
counted warnings from ArkLibEvil/, charging a neighbouring tree's
warnings to the ArkLib budget gate.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT = REPO_ROOT / "scripts" / "check-warning-log.py"


class PathPrefixBoundaryTests(unittest.TestCase):
    def _run(self, log_text: str, *prefixes: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "build.log"
            log.write_text(log_text, encoding="utf-8")
            argv = [sys.executable, str(SCRIPT), str(log)]
            for prefix in prefixes:
                argv += ["--path-prefix", prefix]
            return subprocess.run(argv, capture_output=True, text=True)

    def test_sibling_tree_with_same_leading_name_is_not_counted(self):
        result = self._run(
            "warning: ArkLibEvil/Foo.lean:1:1: declaration uses 'sorry'\n",
            "ArkLib",
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("No", result.stdout)

    def test_directory_and_file_prefixes_still_match(self):
        log = "warning: ArkLib/Data/Bar.lean:2:3: declaration uses 'sorry'\n"
        self.assertEqual(self._run(log, "ArkLib").returncode, 1)
        self.assertEqual(self._run(log, "ArkLib/").returncode, 1)
        self.assertEqual(self._run(log, "ArkLib/Data").returncode, 1)
        self.assertEqual(self._run(log, "ArkLib/Data/Bar.lean").returncode, 1)
        self.assertEqual(self._run(log, "ArkLib/DataEvil").returncode, 0)


if __name__ == "__main__":
    unittest.main()
