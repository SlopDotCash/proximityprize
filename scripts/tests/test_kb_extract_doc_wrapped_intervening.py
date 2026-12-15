"""A docstring survives a wrapped intervening open/variable command."""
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


class WrappedInterveningTests(unittest.TestCase):
    def test_wrapped_open_and_variable_keep_the_docstring(self):
        for middle in ("open\n  Foo\n", "variable\n  (x : Nat)\n",
                       "open Foo\n  Bar\n"):
            decls = decls_for("/-- Doc. -/\n" + middle
                              + "theorem bar : True := trivial\n")
            self.assertEqual([(d["name"], d["doc"]) for d in decls],
                             [("bar", "Doc.")], middle)

    def test_plain_intervening_command_unchanged(self):
        decls = decls_for("/-- Doc. -/\nopen Foo\n"
                          "theorem bar : True := trivial\n")
        self.assertEqual(decls[0]["doc"], "Doc.")

    def test_other_code_still_drops_the_docstring(self):
        decls = decls_for("/-- Doc. -/\nopen Foo\n"
                          "example : True := trivial\n"
                          "theorem bar : True := trivial\n")
        self.assertEqual(decls[0]["doc"], "")


if __name__ == "__main__":
    unittest.main()
