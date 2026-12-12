import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "integration"))
import audit_public_declarations as audit
import extract_downstream_extensions as extractor


def names(source: str):
    return [c.full_name for c in extractor.parse_commands(source) if c.kind in extractor.DECL_KINDS]


class QuotedDottedNamespaceTests(unittest.TestCase):
    def test_extractor_keeps_quoted_dotted_namespace_atomic(self):
        source = "namespace «A.B»\ndef inside := 1\nend «A.B»\ndef outside := 2\n"
        self.assertEqual(names(source), ["«A.B».inside", "outside"])

    def test_audit_keeps_quoted_dotted_namespace_atomic(self):
        source = (
            "module\nnamespace «A.B»\npublic section\ndef inside := 1\n"
            "end\nend «A.B»\ndef outside := 2\n"
        )
        self.assertEqual([r["name"] for r in audit.public_declarations(source)], ["«A.B».inside"])

    def test_quoted_dotted_section(self):
        source = "module\npublic section «S.T»\ndef inside := 1\nend «S.T»\ndef outside := 2\n"
        self.assertEqual(names(source), ["inside", "outside"])
        self.assertEqual([r["name"] for r in audit.public_declarations(source)], ["inside"])

    def test_quoted_punctuation_is_preserved(self):
        for component in ('«a.--b»', '«b./-c»', '«a."b»', '«a.  b»'):
            with self.subTest(component=component):
                source = f"namespace {component}\ndef x := 1\nend {component}\ndef y := 2\n"
                expected = [f"{component}.x", "y"]
                self.assertEqual(names(source), expected)
                self.assertEqual([r["name"] for r in audit.public_declarations(source)], expected)
                self.assertIn(component, extractor.normalize_command(source))

    def test_quoted_component_under_plain_namespace(self):
        source = "namespace Foo.«a.b»\ndef x := 1\nend «a.b»\nend Foo\n"
        self.assertEqual(names(source), ["Foo.«a.b».x"])


if __name__ == "__main__":
    unittest.main()
