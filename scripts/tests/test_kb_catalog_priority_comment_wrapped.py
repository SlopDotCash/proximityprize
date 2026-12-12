"""A priority instance name may wrap past a trailing comment.

``instance (priority := 100) -- note`` with the name on the next line
was catalogued as anonymous: the wrapped-name lookahead only ran when
the priority clause ended the line exactly, and the comment after it
defeated that check.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class PriorityCommentWrappedTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_name_wrapped_past_comment(self):
        decls = self.parse(
            "instance (priority := 100) -- note\n"
            "  myInst : Inhabited Nat := ⟨0⟩\n")
        self.assertEqual([d["name"] for d in decls], ["myInst"])

    def test_anonymous_priority_instance_stays_anonymous(self):
        decls = self.parse(
            "instance (priority := 100) : Inhabited Nat := ⟨0⟩\n")
        self.assertEqual([d["name"] for d in decls], ["_anon_instance_1"])


if __name__ == "__main__":
    unittest.main()
