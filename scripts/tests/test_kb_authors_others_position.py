"""Only a trailing `and others` is BibTeX's et-al marker.

split_authors dropped every author spelled "others" wherever it
appeared, so a standalone or non-trailing name was silently deleted
from the bibliography export. The marker is trailing-only: after at
least one real author, braced or not.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


class AuthorsOthersPositionTests(unittest.TestCase):
    def test_trailing_marker_is_dropped(self):
        self.assertEqual(
            common.split_authors("Guruswami, Venkatesan and others"),
            ["Guruswami, Venkatesan"])
        self.assertEqual(
            common.split_authors("Smith, John and {others}"),
            ["Smith, John"])

    def test_non_trailing_others_stays(self):
        self.assertEqual(common.split_authors("others"), ["others"])
        self.assertEqual(
            common.split_authors("others and Smith, John"),
            ["others", "Smith, John"])
        self.assertEqual(
            common.split_authors("Smith, John and others and Doe, Jane"),
            ["Smith, John", "others", "Doe, Jane"])


if __name__ == "__main__":
    unittest.main()
