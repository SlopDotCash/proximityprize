"""Named-anchor tag tests for ``check-docs-integrity.py``.

Only ``<a name=...>`` exposes a named anchor.  The old pattern
``<a[^>]+?name=...`` also matched elements whose tag name merely starts
with ``a`` -- ``<abbr name="x">``, ``<article name="x">`` -- so a link to
``#x`` passed the docs gate although no browser resolves that fragment.
The checker also ignored stray command-line arguments entirely.
"""

import importlib.util
from pathlib import Path
import tempfile
import unittest


class DocsIntegrityAnchorTagNameTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_anchor_tag_name",
            Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
        self.checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.checker)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def anchors(self, text: str) -> set[str]:
        path = self.root / "doc.md"
        path.write_text(text, encoding="utf-8")
        return self.checker.markdown_anchors(path)

    def test_name_on_a_like_tags_is_not_an_anchor(self):
        anchors = self.anchors(
            '# Title\n\n<abbr name="abbr-anchor">x</abbr>\n'
            '<article name="article-anchor">y</article>\n'
            '<aside name="aside-anchor">z</aside>\n')
        self.assertNotIn("abbr-anchor", anchors)
        self.assertNotIn("article-anchor", anchors)
        self.assertNotIn("aside-anchor", anchors)

    def test_name_on_anchor_tag_still_counts(self):
        anchors = self.anchors(
            '# Title\n\n<a name="real"></a>\n<A NAME="upper"></A>\n'
            "<a\nname='newline'></a>\n"
            '<a href="#real" name="both"></a>\n')
        self.assertTrue({"real", "upper", "newline", "both"} <= anchors)

    def test_id_on_any_element_still_counts(self):
        anchors = self.anchors('# Title\n\n<aside id="by-id"></aside>\n')
        self.assertIn("by-id", anchors)

    def test_stray_arguments_are_refused(self):
        self.assertEqual(self.checker.main(["--help"]), 2)
        self.assertEqual(self.checker.main(["docs/guide.md"]), 2)


if __name__ == "__main__":
    unittest.main()
