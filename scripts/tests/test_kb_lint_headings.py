"""Tests for KB required-heading matching."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class RequiredHeadingTests(unittest.TestCase):
    def test_exact_heading_line_passes(self):
        self.assertTrue(lint.has_required_heading("## At A Glance\n\nText.\n", "## At A Glance"))
        self.assertTrue(lint.has_required_heading("## At A Glance ##\n", "## At A Glance"))

    def test_longer_heading_and_prose_mention_do_not_pass(self):
        self.assertFalse(lint.has_required_heading("## At A GlanceXYZ\n", "## At A Glance"))
        self.assertFalse(
            lint.has_required_heading("See ## At A Glance below.\n", "## At A Glance")
        )
        self.assertFalse(lint.has_required_heading("### At A Glance\n", "## At A Glance"))


if __name__ == "__main__":
    unittest.main()
