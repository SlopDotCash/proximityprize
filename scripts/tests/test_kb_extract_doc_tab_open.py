"""A docstring survives an intervening tab-spelled open command."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as extract


def decls_for(source):
    with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", delete=False, encoding="utf-8") as handle:
        handle.write(source)
        path = Path(handle.name)
    try:
        return extract.parse_file(path)
    finally:
        path.unlink()


class DocTabOpenTests(unittest.TestCase):
    def test_doc_survives_tab_open(self):
        decls = decls_for(
            "/-- Doc. -/\nopen\tFoo\ntheorem bar : True := trivial\n")
        self.assertEqual([(d["name"], d["doc"]) for d in decls],
                         [("bar", "Doc.")])

    def test_doc_survives_space_open_and_tab_variable(self):
        decls = decls_for(
            "/-- Doc. -/\nopen Foo\ntheorem bar : True := trivial\n")
        self.assertEqual(decls[0]["doc"], "Doc.")
        decls = decls_for(
            "/-- Doc. -/\nvariable\t(x : Nat)\n"
            "theorem bar : True := trivial\n")
        self.assertEqual(decls[0]["doc"], "Doc.")

    def test_doc_still_dropped_by_other_code(self):
        decls = decls_for(
            "/-- Doc. -/\ndef other : Nat := 1\n"
            "theorem bar : True := trivial\n")
        self.assertEqual([(d["name"], d["doc"]) for d in decls],
                         [("other", "Doc."), ("bar", "")])


if __name__ == "__main__":
    unittest.main()
