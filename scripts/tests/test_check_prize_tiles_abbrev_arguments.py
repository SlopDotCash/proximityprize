#!/usr/bin/env python3
"""The prize-tile replay must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--p 769`` or ``--j`` silently replayed that submission and printed
its JSON report -- exactly as if ``--pr`` / ``--json`` had been given
-- instead of refusing the mistyped command line.
"""
import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import check_prize_tiles as tiles


class CheckPrizeTilesAbbrevArguments(unittest.TestCase):
    def test_abbreviated_options_refused_before_reading(self):
        abbreviated = (
            ["ignored", "--p", "769"],
            ["ignored", "--pr", "769", "--j"],
            ["ignored", "--h"],
        )
        with (
            patch.object(tiles, "read_source") as read,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            for argv in abbreviated:
                with self.subTest(argv=argv):
                    with self.assertRaises(SystemExit) as err:
                        tiles.main(argv)
                    self.assertEqual(err.exception.code, 2)
            read.assert_not_called()

    def test_exact_options_still_reach_the_replay(self):
        errors = io.StringIO()
        with (
            patch.object(
                tiles,
                "read_source",
                side_effect=OSError("missing pinned object"),
            ) as read,
            contextlib.redirect_stderr(errors),
        ):
            self.assertEqual(
                tiles.main(["ignored", "--pr", "769", "--json"]), 1)
        read.assert_called()
        self.assertIn(
            "Tile replay failed: missing pinned object", errors.getvalue())


if __name__ == "__main__":
    unittest.main()
