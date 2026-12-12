"""revert_nav must refuse extra arguments instead of rewriting anyway.

Its entry point only checked for too FEW arguments, so
`revert_nav.py <dir> --dry-run` (or a second directory) silently dropped
the extra argument and rewrote every page -- the opposite of what a
mistyped --dry-run asks for. inject_nav already refuses extras.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
NAV = '<div id="arklib-global-nav"><div>nav</div></div>'


class RevertNavArgumentsTest(unittest.TestCase):
    def test_extra_argument_is_refused_and_nothing_rewritten(self):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(NAV + "body", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(ROOT / "scripts/revert_nav.py"),
                 directory, "--dry-run"],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(page.read_text(encoding="utf-8"), NAV + "body")

    def test_single_argument_still_reverts(self):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(NAV + "body", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(ROOT / "scripts/revert_nav.py"), directory],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 0)
            self.assertEqual(page.read_text(encoding="utf-8"), "body")


if __name__ == "__main__":
    unittest.main()
