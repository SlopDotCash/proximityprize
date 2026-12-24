"""A BOM or a quoted line separator must not break the clean-room manifest.

``parse_manifest`` read plain utf-8, so an editor BOM prefixed the
first status field and that entry failed the status check, and it
split with ``splitlines()``, which also breaks on U+2028 and friends
-- characters a guillemet-quoted name component may contain -- cutting
such an entry in two. ``axiom_audit.py`` already reads its manifest
with utf-8-sig and splits on "\n" only for the same reasons.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
SPEC = importlib.util.spec_from_file_location(
    "cleanroom_manifest_bom",
    Path(__file__).resolve().parents[1]
    / "proximity_prize_cleanroom_audit.py")
audit = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = audit
SPEC.loader.exec_module(audit)


class ManifestBomTests(unittest.TestCase):
    def parse(self, text):
        with tempfile.TemporaryDirectory() as folder:
            manifest = Path(folder) / "targets.txt"
            manifest.write_text(text, encoding="utf-8")
            return audit.parse_manifest(manifest)

    def test_bom_and_quoted_line_separator(self):
        entries = self.parse(
            "\ufeffactive ArkLib.Foo bar True\n"
            "pending ArkLib.Foo \u00abmain\u2028theorem\u00bb True\n")
        self.assertEqual(len(entries), 2)
        self.assertEqual(
            (entries[0].status, entries[0].decl), ("active", "bar"))
        self.assertEqual(entries[1].decl, "\u00abmain\u2028theorem\u00bb")
        self.assertEqual(entries[1].conclusion, "True")

    def test_plain_manifest_unchanged(self):
        entries = self.parse("pending ArkLib.Foo bar True sorryAx\n")
        self.assertEqual(
            (entries[0].status, entries[0].decl, entries[0].conclusion),
            ("pending", "bar", "True"))


if __name__ == "__main__":
    unittest.main()
