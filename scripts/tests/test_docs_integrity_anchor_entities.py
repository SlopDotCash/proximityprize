import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "check_docs_integrity",
    Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
checker = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = checker
spec.loader.exec_module(checker)


class AnchorEntitiesTest(unittest.TestCase):
    def test_explicit_anchor_entities_are_decoded(self):
        with tempfile.TemporaryDirectory() as folder:
            guide = Path(folder) / "guide.md"
            guide.write_text(
                '# Guide\n\n<div id="fish&amp;chips"></div>\n'
                '<a name="a&#98;c"></a>\n'
                "<h2 id='caf&eacute;'>H</h2>\n",
                encoding="utf-8")
            self.assertEqual(
                checker.markdown_anchors(guide),
                {"guide", "fish&chips", "abc", "café"})


if __name__ == "__main__":
    unittest.main()
