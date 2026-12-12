"""A required heading inside frontmatter is not a body heading.

Heading-shaped lines in the frontmatter block (YAML comments there)
satisfied the required-heading check even when the rendered body had
none of the required sections, so a stub page with the headings
parked in its frontmatter passed lint.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))
import lint

HEADINGS = "\n".join(lint.REQUIRED_PAPER_HEADINGS) + "\n"


class HeadingInFrontmatterTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.papers = self.root / "docs" / "kb" / "papers"
        self.sources = self.root / "docs" / "kb" / "sources"
        self.papers.mkdir(parents=True)
        self.sources.mkdir(parents=True)
        self.patches = [
            mock.patch.object(lint, "REPO_ROOT", self.root),
            mock.patch.object(lint, "PAPERS_DIR", self.papers),
            mock.patch.object(lint, "SOURCES_DIR", self.sources),
        ]
        for patch in self.patches:
            patch.start()

    def tearDown(self):
        for patch in self.patches:
            patch.stop()
        self.tmp.cleanup()

    def lint_page(self, text):
        (self.papers / "Smith2020.md").write_text(text, encoding="utf-8")
        errors, _warnings, _keys = lint.lint_paper_pages({"Smith2020"})
        return errors

    def test_headings_only_in_frontmatter_are_missing(self):
        errors = self.lint_page(
            "---\nbibkey: Smith2020\n" + HEADINGS + "---\n\n# Smith2020\n"
        )
        for heading in lint.REQUIRED_PAPER_HEADINGS:
            self.assertTrue(
                any(heading in error for error in errors),
                f"{heading} not reported missing: {errors}",
            )

    def test_headings_after_delimiter_in_multiline_field_are_still_hidden(self):
        errors = self.lint_page(
            '---\nbibkey: Smith2020\ntitle: "first\n---\nsecond"\n'
            + HEADINGS + "---\n\n# Smith2020\n"
        )
        for heading in lint.REQUIRED_PAPER_HEADINGS:
            self.assertTrue(any(heading in error for error in errors))

    def test_headings_in_body_still_pass(self):
        errors = self.lint_page(
            "---\nbibkey: Smith2020\n---\n\n# Smith2020\n\n" + HEADINGS
        )
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
