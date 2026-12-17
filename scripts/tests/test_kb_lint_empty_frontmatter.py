"""Tests for an empty frontmatter block on a paper page."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class EmptyFrontmatterTests(unittest.TestCase):
    def test_empty_frontmatter_is_not_unterminated(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            papers.mkdir(parents=True)
            headings = "\n\n".join(lint.REQUIRED_PAPER_HEADINGS)
            (papers / "K.md").write_text(
                f"---\n---\n\n{headings}\n", encoding="utf-8"
            )
            with mock.patch.object(lint, "REPO_ROOT", root), mock.patch.object(
                lint, "PAPERS_DIR", papers
            ):
                errors, _warnings, _keys = lint.lint_paper_pages({"K"})
        self.assertFalse(
            any("unterminated frontmatter" in error for error in errors),
            errors,
        )

    def test_unterminated_frontmatter_still_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            papers.mkdir(parents=True)
            (papers / "K.md").write_text(
                "---\nbibkey: K\n\n## At A Glance\n", encoding="utf-8"
            )
            with mock.patch.object(lint, "REPO_ROOT", root), mock.patch.object(
                lint, "PAPERS_DIR", papers
            ):
                errors, _warnings, _keys = lint.lint_paper_pages({"K"})
        self.assertTrue(
            any("unterminated frontmatter" in error for error in errors),
            errors,
        )


if __name__ == "__main__":
    unittest.main()
