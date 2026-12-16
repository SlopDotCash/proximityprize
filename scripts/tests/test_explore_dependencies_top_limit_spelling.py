"""The explorer's --top limit is a plain decimal spelling only.

nonnegative_int used int(), so `--top 1_0`, `--top +5`, `--top " 5 "`,
and a non-ASCII digit spelling all silently selected a limit. Only the
documented plain digits should count, in the CLI and interactive `top`.
"""
import argparse
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore


class TopLimitSpellingTest(unittest.TestCase):
    def test_plain_decimal_spellings_parse(self):
        self.assertEqual(explore.nonnegative_int("0"), 0)
        self.assertEqual(explore.nonnegative_int("10"), 10)

    def test_int_only_spellings_are_refused(self):
        for spelling in ("1_0", "+5", " 5", "5 ", "\u0665", "-1", ""):
            with self.subTest(spelling=spelling):
                with self.assertRaises(argparse.ArgumentTypeError):
                    explore.nonnegative_int(spelling)


if __name__ == "__main__":
    unittest.main()
