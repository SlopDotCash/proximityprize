"""Required paper headings inside a fenced code block must not pass the lint."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from lint import REQUIRED_PAPER_HEADINGS, without_fenced_blocks


class FencedHeadings(unittest.TestCase):
    def test_headings_only_inside_fence_are_not_visible(self):
        text = "# Paper\n\n```markdown\n" + "\n".join(REQUIRED_PAPER_HEADINGS) + "\n```\n"
        visible = without_fenced_blocks(text)
        for heading in REQUIRED_PAPER_HEADINGS:
            self.assertNotIn(heading, visible)

    def test_headings_outside_fence_stay_visible(self):
        text = "\n\n".join(REQUIRED_PAPER_HEADINGS) + "\n\n```\ncode\n```\n"
        visible = without_fenced_blocks(text)
        for heading in REQUIRED_PAPER_HEADINGS:
            self.assertIn(heading, visible)

    def test_tilde_fence_and_unterminated_fence(self):
        self.assertNotIn("## At A Glance", without_fenced_blocks("~~~\n## At A Glance\n~~~\n"))
        self.assertNotIn("## At A Glance", without_fenced_blocks("```\n## At A Glance\n"))


if __name__ == "__main__":
    unittest.main()
