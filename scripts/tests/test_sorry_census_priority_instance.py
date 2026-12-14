"""Priority instances own their holes under their own names in the census."""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import sorry_census


def decls(source: str) -> list[str]:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        return [row["decl"] for row in sorry_census.census(root)]


class PriorityInstance(unittest.TestCase):
    def test_named_priority_instances_keep_their_names(self) -> None:
        source = (
            "instance (priority := low) fooInst : Inhabited Nat := ⟨sorry⟩\n"
            "instance (priority := high) barInst : Inhabited Nat := ⟨sorry⟩\n"
        )
        self.assertEqual(decls(source), ["instance fooInst", "instance barInst"])

    def test_anonymous_priority_instance_stays_bare(self) -> None:
        source = "instance (priority := low) : Inhabited Nat := ⟨sorry⟩\n"
        self.assertEqual(decls(source), ["instance"])

    def test_priority_comments_and_quoted_names(self) -> None:
        source = (
            "public instance (priority := /- ) -/ low)\n"
            "  /- note -/ N.«some name» : Inhabited Nat := ⟨sorry⟩\n"
            "instance (priority : Nat) : Inhabited Nat := ⟨sorry⟩\n"
        )
        self.assertEqual(decls(source), ["instance N.«some name»", "instance"])

    def test_keyword_prefix_does_not_replace_owner(self) -> None:
        source = (
            "def owner : Nat :=\n"
            "  instanceValue sorry\n"
        )
        self.assertEqual(decls(source), ["def owner"])

    def test_plain_instance_and_example_unchanged(self) -> None:
        source = (
            "instance bazInst : Inhabited Nat := ⟨sorry⟩\n"
            "example : True := sorry\n"
        )
        self.assertEqual(decls(source), ["instance bazInst", "example"])


if __name__ == "__main__":
    unittest.main()
