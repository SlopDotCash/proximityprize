"""Rendered spellings of a required heading satisfy the paper-page lint."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class RenderedHeadingTests(unittest.TestCase):
    def test_inline_markup_forms(self):
        for text in ("## *At A Glance*\n", "## **At** A Glance\n",
                     "## [At A Glance](#at-a-glance)\n",
                     "## `At A Glance`\n"):
            self.assertTrue(
                lint.has_required_heading(text, "## At A Glance"), text)

    def test_setext_form_at_same_level(self):
        self.assertTrue(lint.has_required_heading(
            "At A Glance\n---\n", "## At A Glance"))
        self.assertFalse(lint.has_required_heading(
            "At A Glance\n===\n", "## At A Glance"))

    def test_prose_and_wrong_level_still_rejected(self):
        for text in ("At A Glance\n", "prose\nAt A Glance\n---\n",
                     "# At A Glance\n", "## At A GlanceXYZ\n",
                     "## At_A_Glance\n"):
            self.assertFalse(
                lint.has_required_heading(text, "## At A Glance"), text)


if __name__ == "__main__":
    unittest.main()
