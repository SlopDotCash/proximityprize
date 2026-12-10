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

    def test_longer_fence_not_closed_by_shorter_run(self):
        # A four-backtick fence quoting a three-backtick example: the inner
        # ``` lines are content, so the heading between them stays hidden
        # and only the heading after the real close is visible.
        text = "````markdown\n```\n## At A Glance\n```\n````\n## Real Heading\n"
        visible = without_fenced_blocks(text)
        self.assertNotIn("## At A Glance", visible)
        self.assertIn("## Real Heading", visible)
        # A longer closing run still closes a shorter opening fence.
        self.assertIn("## After", without_fenced_blocks("```\ncode\n````\n## After\n"))
        self.assertNotIn("## Hidden", without_fenced_blocks("~~~~\n~~~\n## Hidden\n~~~\n~~~~\n"))

    def test_closing_fence_may_not_carry_info_string(self):
        # CommonMark: a closing fence cannot have an info string, so
        # ``` notaclose is fence content; the heading after it stays
        # hidden and only the heading after the real close is visible.
        text = "```\ncode\n``` notaclose\n## Hidden\n```\n## After\n"
        visible = without_fenced_blocks(text)
        self.assertNotIn("## Hidden", visible)
        self.assertIn("## After", visible)
        # Trailing spaces on a closing fence are still a close.
        self.assertIn("## After", without_fenced_blocks("```\ncode\n```   \n## After\n"))
        self.assertNotIn("## Hidden", without_fenced_blocks("~~~\ncode\n~~~ info\n## Hidden\n~~~\n"))

    def test_tilde_fence_and_unterminated_fence(self):
        self.assertNotIn("## At A Glance", without_fenced_blocks("~~~\n## At A Glance\n~~~\n"))
        self.assertNotIn("## At A Glance", without_fenced_blocks("```\n## At A Glance\n"))


if __name__ == "__main__":
    unittest.main()
