import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "check_docs_integrity_anchor_quoted_gt",
    Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
checker = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = checker
spec.loader.exec_module(checker)


class AnchorQuotedGreaterThanTests(unittest.TestCase):
    def anchors(self, body):
        with tempfile.TemporaryDirectory() as folder:
            guide = Path(folder) / "guide.md"
            guide.write_text("# Guide\n\n" + body, encoding="utf-8")
            return checker.markdown_anchors(guide)

    def test_id_after_quoted_greater_than_counts(self):
        self.assertEqual(
            self.anchors('<div title="a>b" id="target"></div>\n'
                         "<section data-note='x>y' id='later'></section>\n"
                         '<a title="a>b" name="named">x</a>\n'),
            {"guide", "target", "later", "named"})

    def test_id_spelling_inside_quoted_text_is_not_an_anchor(self):
        self.assertEqual(
            self.anchors('<div title=" id=\'ghost\' " id="real"></div>\n'
                         '<p data-id="shadow">x</p>\n'),
            {"guide", "real"})


if __name__ == "__main__":
    unittest.main()
