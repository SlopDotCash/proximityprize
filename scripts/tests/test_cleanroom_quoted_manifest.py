import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
SPEC = importlib.util.spec_from_file_location(
    "cleanroom_quoted_manifest",
    Path(__file__).resolve().parents[1]
    / "proximity_prize_cleanroom_audit.py")
audit = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = audit
SPEC.loader.exec_module(audit)


class QuotedManifestFieldTests(unittest.TestCase):
    def parse(self, text):
        with tempfile.TemporaryDirectory() as folder:
            manifest = Path(folder) / "targets.txt"
            manifest.write_text(text, encoding="utf-8")
            return audit.parse_manifest(manifest)

    def test_quoted_components_with_spaces_stay_one_field(self):
        entries = self.parse(
            "active ArkLib.\u00abFoo Bar\u00bb "
            "\u00abmain theorem\u00bb True \u00abextra axiom\u00bb\n")
        self.assertEqual(len(entries), 1)
        self.assertEqual(entries[0].module, "ArkLib.\u00abFoo Bar\u00bb")
        self.assertEqual(entries[0].decl, "\u00abmain theorem\u00bb")
        self.assertEqual(entries[0].conclusion, "True")
        self.assertEqual(
            entries[0].extra_forbidden, ("\u00abextra axiom\u00bb",))

    def test_plain_manifest_fields_unchanged(self):
        entries = self.parse("pending ArkLib.Foo bar True sorryAx\n")
        self.assertEqual(
            (entries[0].module, entries[0].decl,
             entries[0].conclusion, entries[0].extra_forbidden),
            ("ArkLib.Foo", "bar", "True", ("sorryAx",)))


if __name__ == "__main__":
    unittest.main()
