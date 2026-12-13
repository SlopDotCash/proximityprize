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
        self.assertEqual(decls[0]["short_name"], "bar")
        self.assertEqual(decls[0]["name"], "Ns.foo.bar")
        self.assertEqual(decls[0]["signature"], "def foo.bar : Nat := 0")

    def test_quoted_second_component_of_qualified_name(self):
        # Review on PR #889 (nalaa-tralalaa): `Foo.«public»` must not
        # capture `Foo.` with a literal trailing dot.
        decls = parse_source(
            "namespace Ns\n\n" "def Foo.«public» : Nat := 0\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "public")
        self.assertEqual(decls[0]["name"], "Ns.Foo.public")
        self.assertEqual(decls[0]["signature"], "def Foo.public : Nat := 0")

    def test_all_components_quoted(self):
        decls = parse_source(
            "namespace Ns\n\n" "theorem «foo».«bar» : True := trivial\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "bar")
        self.assertEqual(decls[0]["name"], "Ns.foo.bar")

    def test_quoted_component_containing_a_dot(self):
        # A dot inside the guillemets belongs to that one component, so the
        # component stays quoted (mirrors `canonical_name`): it must not be
        # confused with three separate components.
        decls = parse_source(
            "namespace Ns\n\n" "def «a.b».c : Nat := 0\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "c")
        self.assertEqual(decls[0]["name"], "Ns.«a.b».c")

    def test_plain_qualified_name_unchanged(self):
        decls = parse_source(
            "namespace Ns\n\n" "def Foo.bar (x : Nat) : Nat := x\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "bar")
        self.assertEqual(decls[0]["name"], "Ns.Foo.bar")

    def test_quoted_qualified_name_wrapped_onto_next_line(self):
        decls = parse_source(
            "namespace Ns\n\n"
            "def\n"
            "  «foo».bar (x : Nat) : Nat :=\n"
            "  x\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "bar")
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


# `section`/`end`/`namespace` lines with a trailing `--` comment must track.
#
# Lean permits a line comment after `section Foo`, `end Foo` and `namespace
# Foo`. The catalog regexes used to require end-of-line right after the name,
# so such a line was silently ignored: the section was never pushed, and its
# labelled `end` then popped through the enclosing namespace, misattributing
# every later declaration in the file (14 of 23 declarations in
# `ArkLib/Extensions/ProofSystem/Binius/BinaryBasefold/CoreInteractionPhase.lean`
# lost their `Binius.BinaryBasefold.CoreInteraction` namespace).
class TrailingCommentScopeTests(unittest.TestCase):
    def parse(self, source):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return extract_declarations.parse_file(path)

    def test_section_and_end_with_trailing_comment_keep_namespace(self):
        decls = self.parse(
            "namespace Foo.Bar\n"
            "\n"
            "section S1 -- first block\n"
            "theorem t1 : True := trivial\n"
            "end S1 -- closes S1\n"
            "\n"
            "section S2 -- second block\n"
            "theorem t2 : True := trivial\n"
            "end S2\n"
            "\n"
            "theorem t3 : True := trivial\n"
            "end Foo.Bar\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("t1", "Foo.Bar"), ("t2", "Foo.Bar"), ("t3", "Foo.Bar")],
        )

    def test_bare_end_with_trailing_comment_closes_section_not_namespace(self):
        decls = self.parse(
            "namespace A\n"
            "section S\n"
            "theorem u : True := trivial\n"
            "end -- closes S\n"
            "theorem v : True := trivial\n"
            "end A\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("u", "A"), ("v", "A")],
        )

    def test_private_section_is_tracked_like_other_sections(self):
        # The module system lets `private` negate an enclosing
        # `public section` for a whole block (`private section`), so the
        # opener is a section like `public section`: leaving it untracked
        # made its `end` pop the enclosing namespace instead.
        decls = self.parse(
            "namespace N\n"
            "private section S\n"
            "theorem u : True := trivial\n"
            "end S\n"
            "theorem v : True := trivial\n"
            "end N\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("u", "N"), ("v", "N")],
        )

    def test_namespace_with_trailing_comment_is_tracked(self):
        decls = self.parse(
            "namespace N -- the namespace\n"
            "theorem w : True := trivial\n"
            "end N\n"
        )
        self.assertEqual(
            [(d["short_name"], d["namespace"]) for d in decls],
            [("w", "N")],
        )


if __name__ == "__main__":
    unittest.main()
