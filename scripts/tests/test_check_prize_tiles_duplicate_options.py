"""check_prize_tiles must refuse duplicate --pr/--json options.

Plain argparse ``store`` is last-wins, so ``--pr 768 --pr 769`` silently
replayed 769 and dropped 768, and ``--json --json`` was accepted as one
flag. Each option names one value/switch, so a repeat is ambiguous.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import check_prize_tiles as tiles


class DuplicateOptionsTests(unittest.TestCase):
    def run_main(self, argv):
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            with contextlib.redirect_stdout(io.StringIO()):
                try:
                    code = tiles.main(argv)
                except SystemExit as error:
                    code = error.code
        return code, stderr.getvalue()

    def test_duplicate_pr_is_refused(self):
        code, err = self.run_main([".", "--pr", "768", "--pr", "769"])
        self.assertEqual(code, 2)
        self.assertIn("may only be given once", err)

    def test_duplicate_json_is_refused(self):
        code, err = self.run_main([".", "--json", "--json"])
        self.assertEqual(code, 2)
        self.assertIn("may only be given once", err)


if __name__ == "__main__":
    unittest.main()
