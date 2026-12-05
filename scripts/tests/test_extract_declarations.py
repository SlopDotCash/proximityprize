"""Tests for declaration extraction (non-ASCII declaration names)."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


def parse_source(source: str) -> list[dict]:
    """Parse one in-memory Lean source via a temp file."""
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "Probe.lean"
        probe.write_text(source, encoding="utf-8")
        return extract_declarations.parse_file(probe)


class DeclarationNameTests(unittest.TestCase):
    def test_quoted_def_name_is_recorded_unquoted(self):
        decls = parse_source(
            "namespace Interaction.Oracle.Protocol\n\n"
            "def «public» (role : Role) (Moves : Type u) : Protocol :=\n"
            "  sorry\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["kind"], "def")
        self.assertEqual(decls[0]["short_name"], "public")
        self.assertEqual(decls[0]["name"], "Interaction.Oracle.Protocol.public")
        self.assertEqual(decls[0]["line"], 3)

    def test_quoted_alias_with_unicode_name(self):
        decls = parse_source(
            "namespace ProtocolSpec\n\n"
            "alias «𝒟_Σ» := duplexSpongeHybridOracle\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["kind"], "alias")
        self.assertEqual(decls[0]["short_name"], "𝒟_Σ")
        self.assertEqual(decls[0]["name"], "ProtocolSpec.𝒟_Σ")

    def test_quoted_name_after_modifier(self):
        decls = parse_source(
            "namespace Interaction.Oracle.TypeTree\n\n"
            "private def «oracle» (Messages : Type u) : TypeTree :=\n"
            "  sorry\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "oracle")
        self.assertEqual(decls[0]["name"], "Interaction.Oracle.TypeTree.oracle")

    def test_quoted_first_component_of_qualified_name(self):
        # Review on PR #889 (nalaa-tralalaa): `«foo».bar` must record the
        # full qualified name, not just `«foo»`.
        decls = parse_source(
            "namespace Ns\n\n" "def «foo».bar : Nat := 0\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "foo.bar")
        self.assertEqual(decls[0]["name"], "Ns.foo.bar")
        self.assertEqual(decls[0]["signature"], "def foo.bar : Nat := 0")

    def test_quoted_second_component_of_qualified_name(self):
        # Review on PR #889 (nalaa-tralalaa): `Foo.«public»` must not
        # capture `Foo.` with a literal trailing dot.
        decls = parse_source(
            "namespace Ns\n\n" "def Foo.«public» : Nat := 0\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "Foo.public")
        self.assertEqual(decls[0]["name"], "Ns.Foo.public")
        self.assertEqual(decls[0]["signature"], "def Foo.public : Nat := 0")

    def test_all_components_quoted(self):
        decls = parse_source(
            "namespace Ns\n\n" "theorem «foo».«bar» : True := trivial\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "foo.bar")
        self.assertEqual(decls[0]["name"], "Ns.foo.bar")

    def test_quoted_component_containing_a_dot(self):
        # A dot inside the guillemets belongs to that one component, so the
        # component stays quoted (mirrors `canonical_name`): it must not be
        # confused with three separate components.
        decls = parse_source(
            "namespace Ns\n\n" "def «a.b».c : Nat := 0\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "«a.b».c")
        self.assertEqual(decls[0]["name"], "Ns.«a.b».c")

    def test_plain_qualified_name_unchanged(self):
        decls = parse_source(
            "namespace Ns\n\n" "def Foo.bar (x : Nat) : Nat := x\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "Foo.bar")
        self.assertEqual(decls[0]["name"], "Ns.Foo.bar")

    def test_quoted_qualified_name_wrapped_onto_next_line(self):
        decls = parse_source(
            "namespace Ns\n\n"
            "def\n"
            "  «foo».bar (x : Nat) : Nat :=\n"
            "  x\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "foo.bar")
        self.assertEqual(decls[0]["name"], "Ns.foo.bar")

    def test_quoted_name_wrapped_onto_next_line(self):
        decls = parse_source(
            "namespace Ns\n\n"
            "def\n"
            "  «public» (x : Nat) : Nat :=\n"
            "  x\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "public")
        self.assertEqual(decls[0]["name"], "Ns.public")

    def test_unicode_letter_name_start(self):
        decls = parse_source(
            "namespace BCIKS20\n\n"
            "theorem βHensel_eq_alpha_mul_of_lift (x : Nat) : x = x := rfl\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["kind"], "theorem")
        self.assertEqual(decls[0]["short_name"], "βHensel_eq_alpha_mul_of_lift")
        self.assertEqual(decls[0]["name"], "BCIKS20.βHensel_eq_alpha_mul_of_lift")

    def test_single_unicode_letter_abbrev(self):
        decls = parse_source(
            "namespace JohnsonBound\n\n" "abbrev ι : Type := Fin 2\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "ι")
        self.assertEqual(decls[0]["name"], "JohnsonBound.ι")

    def test_unicode_alias_name(self):
        decls = parse_source(
            "namespace ProtocolSpec\n\n"
            "alias 𝒟_𝔖 := duplexSpongeChallengeOracle\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "𝒟_𝔖")
        self.assertEqual(decls[0]["name"], "ProtocolSpec.𝒟_𝔖")

    def test_anonymous_instance_still_anonymous(self):
        decls = parse_source(
            "namespace Hachi\n\n"
            "instance : NeZero hachiQ := ⟨by norm_num [hachiQ]⟩\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["kind"], "instance")
        self.assertTrue(decls[0]["short_name"].startswith("_anon_instance_"))

    def test_plain_declaration_unchanged(self):
        decls = parse_source(
            "namespace Ns\n\n"
            "theorem foo_add_comm (a b : Nat) : a + b = b + a := by omega\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "foo_add_comm")
        self.assertEqual(decls[0]["name"], "Ns.foo_add_comm")
        self.assertEqual(
            decls[0]["signature"], "theorem foo_add_comm (a b : Nat) : a + b = b + a := by omega"
        )


if __name__ == "__main__":
    unittest.main()
