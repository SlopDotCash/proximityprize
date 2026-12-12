"""Regression tests: ATX heading separator may be 2+ spaces or a tab."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint

HEADING = "## At A Glance"


class HeadingSpacingTests(unittest.TestCase):
    def test_two_spaces_after_hashes(self):
        self.assertTrue(lint.has_required_heading("##  At A Glance\n", HEADING))

    def test_tab_after_hashes(self):
        self.assertTrue(lint.has_required_heading("##\tAt A Glance\n", HEADING))

    def test_tab_before_closing_sequence(self):
        self.assertTrue(lint.has_required_heading("## At A Glance\t##\n", HEADING))

    def test_no_space_is_not_a_heading(self):
        self.assertFalse(lint.has_required_heading("##At A Glance\n", HEADING))

    def test_exact_and_longer_still_behave(self):
        self.assertTrue(lint.has_required_heading("## At A Glance\n", HEADING))
        self.assertFalse(lint.has_required_heading("##  At A GlanceXYZ\n", HEADING))
        self.assertFalse(lint.has_required_heading("###  At A Glance\n", HEADING))


if __name__ == "__main__":
    unittest.main()
