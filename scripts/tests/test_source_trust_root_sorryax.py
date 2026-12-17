import importlib.util
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
spec = importlib.util.spec_from_file_location(
    "source_trust_audit",
    Path(__file__).resolve().parents[1] / "source-trust-audit.py")
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)


def tokens(source):
    return [(item.kind, item.token)
            for item in audit.scan_source("Fixture.lean", source)]


class RootSorryAxTest(unittest.TestCase):
    def test_root_qualified_sorryax_is_inventoried(self):
        self.assertEqual(
            tokens("def f : Nat := _root_.sorryAx\n"),
            [("admission", "_root_.sorryAx")])
        self.assertEqual(
            tokens("theorem t : True := _root_.sorryAx\n"),
            [("admission", "_root_.sorryAx")])

    def test_other_qualified_names_are_not_admissions(self):
        self.assertEqual(tokens("def f := Foo.sorryAx\n"), [])
        self.assertEqual(tokens("def f := _root_.Foo.sorryAx\n"), [])
        self.assertEqual(tokens("def f := `sorryAx\n"), [])
        self.assertEqual(tokens("def f := x_root_.sorryAx\n"), [])


if __name__ == "__main__":
    unittest.main()
