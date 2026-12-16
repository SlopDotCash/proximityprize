"""Regression tests: --pr reads plain decimal digits only."""

import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import check_prize_tiles as tiles


class PrIntSpellingTests(unittest.TestCase):
    def test_non_plain_pr_spellings_are_refused(self):
        for spelling in ("76_8", "+768", " 768", "٧٦٨"):
            with self.subTest(spelling=spelling):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as caught:
                        tiles.main([".", "--pr", spelling])
                self.assertEqual(caught.exception.code, 2)

    def test_plain_pr_still_parses(self):
        report = {
            "pr": 768, "table": "p30R3NgTiles", "passed": True,
            "matches_expected": True, "layer_failures": [], "tiles": [1],
            "cost_failures": [], "uncovered": [], "shape_count": 1,
        }
        with patch.object(tiles, "replay", return_value=report) as replay:
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(tiles.main([".", "--pr", "768"]), 0)
        replay.assert_called_once()


if __name__ == "__main__":
    unittest.main()
