"""The text summary must group quoted spellings under their category.

`canonical_module_name` reads `«ArkLib».Data.Foo` and `ArkLib.«Data».Bar`
as the same modules as `ArkLib.Data.Foo` / `ArkLib.Data.Bar`, and the
top-level graph already groups them that way. The text summary grouped
on the raw spelling, so the quoted-root module vanished from every
category section and the quoted category formed its own `«DATA»`
heading beside `DATA`.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class QuotedRootSummaryTests(unittest.TestCase):
    def test_quoted_spellings_share_the_plain_category(self):
        graph = {
            "«ArkLib».Data.Foo": ["ArkLib.«Data».Bar"],
            "ArkLib.«Data».Bar": [],
            "ArkLib.Data.Baz": [],
        }
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "summary.txt"
            gdg.generate_text_summary(graph, str(out))
            text = out.read_text(encoding="utf-8")
        self.assertEqual(text.count("DATA MODULES:"), 1)
        self.assertNotIn("«DATA» MODULES:", text)
        self.assertIn("«ArkLib».Data.Foo (0 dependencies)", text)
        self.assertIn("ArkLib.«Data».Bar (1 dependencies)", text)
        self.assertIn("ArkLib.Data.Baz (0 dependencies)", text)


if __name__ == "__main__":
    unittest.main()
