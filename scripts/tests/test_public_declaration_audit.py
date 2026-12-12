"""Public ownership must respect Lean's module visibility, not just spelling."""

from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from audit_public_declarations import audit, public_declarations


class PublicDeclarationAuditTests(unittest.TestCase):
    def names(self, source):
        return [record["name"] for record in public_declarations(source)]

    def test_classic_public_private_and_anonymous(self):
        self.assertEqual(self.names("namespace N\ndef visible := 1\n"
                                    "private def hidden := 2\ninstance : Inhabited Nat := ⟨0⟩\nend N\n"),
                         ["N.visible"])

    def test_module_defaults_private_until_public_section(self):
        self.assertEqual(self.names("module\ndef hidden := 1\n"
                                    "public def visible := 2\ndef stillHidden := 3\n"
                                    "@[expose] public section\ndef exposed := 4\n"
                                    "namespace N\ntheorem fact : True := True.intro\nend N\n"),
                         ["visible", "exposed", "N.fact"])

    def test_nested_attribute_brackets_do_not_hide_public(self):
        self.assertEqual(
            self.names(
                "module\n"
                "@[foo [1]] public def visible := 2\n"
                "@[bar [2]] public section\n"
                "def exposed := 3\n"
            ),
            ["visible", "exposed"],
        )

    def test_public_section_ends_without_leaking_visibility(self):
        self.assertEqual(self.names("module\npublic section Named\nnamespace Outer.Inner\n"
                                    "def δ := 1\nend Inner\nend Named\ndef hidden := 2\n"),
                         ["Outer.Inner.δ"])

    def test_mutual_blocks_do_not_pop_the_enclosing_namespace(self):
        # GGR11EraseDecodeTree.lean: five `mutual ... end` blocks sit inside
        # `namespace InterleavedCode.GGR11.EraseDecodeTree`; each bare `end`
        # used to pop one namespace level, so the 89 declarations after them
        # were catalogued without their namespace prefix.
        self.assertEqual(self.names(
            "namespace InterleavedCode.GGR11\nnamespace EraseDecodeTree\n"
            "mutual\n  def leafCount : Nat := 0\nend\n"
            "mutual\n  def blueDepth : Nat := 0\nend\n"
            "theorem leafCount_leaf : True := True.intro\n"
            "end EraseDecodeTree\n"
            "theorem topLevel : True := True.intro\n"
            "end InterleavedCode.GGR11\n"),
            ["InterleavedCode.GGR11.EraseDecodeTree.leafCount_leaf",
             "InterleavedCode.GGR11.topLevel"])

    def test_mutual_blocks_do_not_pop_public_namespace_visibility(self):
        # In a module file a `mutual ... end` inside a public namespace used
        # to pop that namespace's visibility, dropping later declarations
        # from the audit entirely.
        self.assertEqual(self.names(
            "module\npublic namespace N\n"
            "mutual\n  def a := 1\nend\n"
            "def b := 2\nend N\n"),
                         ["N.b"])

    def test_comments_strings_and_same_short_name_do_not_make_collisions(self):
        self.assertEqual(self.names('/- public def fake := 1 -/\nnamespace A\n'
                                    'def x := "theorem fake : True := True.intro"\nend A\n'
                                    'namespace B\ndef x := 2\nend B\n'), ["A.x", "B.x"])

    def test_report_detects_distinct_bodies_and_bounds_details(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            paths = ["ArkLib/A.lean", "ArkLib/B.lean"]
            for index, path in enumerate(paths):
                (root / path).write_text(f"def first := {index}\ndef second := {index}\n")
            with patch("audit_public_declarations.subprocess.check_output",
                       return_value=("\0".join(paths) + "\0").encode()):
                report = audit(root, limit=1)
            self.assertEqual(report["source_files"], 2)
            self.assertEqual(report["public_named_records"], 4)
            self.assertEqual(report["duplicate_names"], 2)
            self.assertEqual(list(report["duplicates"]), ["first"])
            self.assertTrue(report["duplicates_truncated"])
            self.assertNotEqual(report["duplicates"]["first"][0]["command_sha256"],
                                report["duplicates"]["first"][1]["command_sha256"])

    def test_research_stays_in_scope_but_acceptance_fixtures_do_not(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            paths = ["ArkLib/Extensions/Production.lean",
                     "ArkLib/Research/ProximityGap/Research.lean",
                     "ArkLib/Tests/Acceptance.lean"]
            for path in paths:
                source = root / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("def sharedName := 1\n")
            with patch("audit_public_declarations.subprocess.check_output",
                       return_value=("\0".join(paths) + "\0").encode()):
                report = audit(root)
            self.assertEqual(report["source_files"], 2)
            self.assertEqual(report["public_named_records"], 2)
            self.assertEqual({row["path"] for row in report["duplicates"]["sharedName"]},
                             set(paths[:2]))


if __name__ == "__main__":
    unittest.main()
