"""A heading inside any CommonMark HTML block is not a rendered heading.

`without_fenced_blocks` recognised type-1 (script/pre/style/textarea)
and type-6 (block-tag list) HTML blocks, but not type 7 (a complete
non-block tag alone on its line, such as `<span>` or
`<custom-element>`), processing instructions (`<? ... ?>`),
declarations (`<!DOCTYPE ...>`) or CDATA sections
(`<![CDATA[ ... ]]>`), so a required heading quoted inside one of
those still satisfied the required-heading check.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

HEADING = "## At A Glance"


def has(text):
    return lint.has_required_heading(lint.without_fenced_blocks(text), HEADING)


class HtmlBlockTypesHeadingTests(unittest.TestCase):
    def test_heading_inside_type7_block_does_not_count(self):
        for opener in ("<span>", "<custom-element>", '<a href="x">',
                       "</span>", "<br/>"):
            with self.subTest(opener=opener):
                self.assertFalse(has(f"{opener}\n## At A Glance\n</span>\n"))

    def test_heading_inside_raw_blocks_does_not_count(self):
        self.assertFalse(has("<?xml\n## At A Glance\n?>\n"))
        self.assertFalse(has("<![CDATA[\n## At A Glance\n]]>\n"))
        self.assertFalse(has("<!DOCTYPE\n## At A Glance\n>\n"))

    def test_type7_after_heading_does_not_count(self):
        self.assertFalse(has("# Paper\n<span>\n## At A Glance\n</span>\n"))

    def test_heading_after_block_still_counts(self):
        self.assertTrue(has("<span>\nquoted\n</span>\n\n## At A Glance\n"))
        self.assertTrue(has("<span>\n\n## At A Glance\n"))
        self.assertTrue(has('<?xml version="1.0"?>\n\n## At A Glance\n'))
        self.assertTrue(has("<!DOCTYPE html>\n\n## At A Glance\n"))

    def test_type7_does_not_interrupt_paragraph(self):
        self.assertTrue(has("intro\n<span>\n## At A Glance\n"))
        self.assertTrue(has("<span>text\n\n## At A Glance\n"))


if __name__ == "__main__":
    unittest.main()
