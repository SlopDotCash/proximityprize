"""A visibility modifier on its own line belongs to the next command.

Lean accepts ``public``/``private`` separated from the declaration by a
newline. ``parse_commands`` treated the modifier-only line as a pending
attribute prefix and dropped its visibility: a ``public`` module
declaration was invisible to the public-declaration audit (so a duplicate
public name went unreported), and a ``private`` helper looked public to
the extractor (``declaration_names`` included it, so it could be removed
as an upstream duplicate).
"""

from pathlib import Path
import sys
import unittest

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
import audit_public_declarations as audit  # noqa: E402
import extract_downstream_extensions as extractor  # noqa: E402


class PendingModifierLine(unittest.TestCase):
    def test_public_on_own_line_is_audited(self):
        records = audit.public_declarations(
            "module\npublic\ntheorem foo : True := trivial\n")
        self.assertEqual([record["name"] for record in records], ["foo"])

    def test_public_after_attribute_line_is_audited(self):
        records = audit.public_declarations(
            "module\n@[simp]\npublic\ntheorem foo : True := trivial\n")
        self.assertEqual([record["name"] for record in records], ["foo"])

    def test_private_on_own_line_is_not_a_public_name(self):
        source = ("namespace N\nprivate\ntheorem foo : True := trivial\n"
                  "theorem bar : True := trivial\nend N\n")
        self.assertEqual(extractor.declaration_names(source), {"N.bar"})
        commands = extractor.parse_commands(source)
        foo = next(c for c in commands if c.name == "foo")
        self.assertTrue(foo.private)

    def test_same_line_modifiers_unchanged(self):
        self.assertEqual(
            [r["name"] for r in audit.public_declarations(
                "module\npublic theorem foo : True := trivial\n")],
            ["foo"])
        self.assertEqual(
            extractor.declaration_names(
                "namespace N\nprivate theorem foo : True := trivial\nend N\n"),
            set())


if __name__ == "__main__":
    unittest.main()
