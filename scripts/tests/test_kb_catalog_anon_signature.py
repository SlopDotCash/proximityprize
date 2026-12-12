"""Anonymous declarations must not duplicate the kind in their signature.

The anonymous branch set the signature tail to the whole raw line and
the record then prepended the kind again, cataloguing
``instance : Inhabited Nat`` with signature
``instance instance : Inhabited Nat``.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class AnonSignatureTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_anon_instance_signature_has_kind_once(self):
        decls = self.parse("instance : Inhabited Nat := ⟨0⟩\n")
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["signature"],
                         "instance : Inhabited Nat := ⟨0⟩")

    def test_named_signature_unchanged(self):
        decls = self.parse("def foo : Nat := 1\n")
        self.assertEqual(decls[0]["signature"], "def foo : Nat := 1")


if __name__ == "__main__":
    unittest.main()
