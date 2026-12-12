"""Non-ASCII declaration names must be catalogued under their real name.

A Lean identifier may be quoted with guillemets to use a keyword as a name
(`def «public» ...`, `def «oracle» ...`), or start with a non-ASCII letter
(`def βHenselAssembledC ...`, `def δ_ε_proximityGap ...`, `def 𝕫 ...`). The
declaration catalog previously had an ASCII-only name pattern, so those real
declarations were recorded as `_anon_def_<line>` with a doubled `def` in the
signature — invisible to the duplicate-spotting that buckets by `short_name`
and skips `_anon_` entries. The repo convention (see
`forbidden_tokens._strip_guillemets`) is that redundant guillemets are
dropped: `«foo».bar` is `foo.bar`.
"""

import sys
from pathlib import Path
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

from extract_declarations import parse_file


class QuotedDeclarationNames(unittest.TestCase):
    def _decls(self, source: str) -> list[dict]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return parse_file(path)

    def test_quoted_public_is_catalogued_by_real_name(self):
        decls = self._decls(
            "namespace Interaction.Oracle\n"
            "namespace Protocol\n"
            "/-- Public move with an explicit sender/receiver role. -/\n"
            "def «public» (role : Role) (Moves : Type u) (rest : Moves → Protocol.{u}) :\n"
            "    Protocol.{u} :=\n"
            "  ⟨.public Moves (fun move => (rest move).tree)⟩\n"
            "end Protocol\n"
            "end Interaction.Oracle\n"
        )
        self.assertEqual(len(decls), 1)
        decl = decls[0]
        self.assertEqual(decl["short_name"], "public")
        self.assertEqual(decl["name"], "Interaction.Oracle.Protocol.public")
        self.assertEqual(decl["kind"], "def")
        self.assertEqual(decl["line"], 4)
        self.assertTrue(decl["signature"].startswith("def public (role : Role)"))
        self.assertNotIn("def def", decl["signature"])

    def test_quoted_oracle_with_instance_implicit(self):
        decls = self._decls(
            "namespace Interaction.Oracle\n"
            "namespace TypeTree\n"
            "def «oracle» (Messages : Type u) (rest : PUnit.{u + 1} → TypeTree) : TypeTree :=\n"
            "  PFunctor.FreeM.liftBind (.oracle Messages) rest\n"
            "end TypeTree\n"
            "end Interaction.Oracle\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "oracle")
        self.assertEqual(decls[0]["name"], "Interaction.Oracle.TypeTree.oracle")

    def test_real_oracle_files_have_no_anon_def(self):
        repo_root = Path(__file__).resolve().parents[2]
        for rel, expected in (
            ("ArkLib/Interaction/Oracle/Protocol.lean",
             {51: "public", 65: "oracle"}),
            ("ArkLib/Interaction/Oracle/TypeTree.lean",
             {76: "public", 81: "oracle"}),
        ):
            decls = parse_file(repo_root / rel)
            by_line = {d["line"]: d for d in decls}
            for line, name in expected.items():
                self.assertIn(line, by_line, f"{rel}:{line} not catalogued")
                self.assertEqual(by_line[line]["short_name"], name)
                self.assertFalse(by_line[line]["short_name"].startswith("_anon_"))

    def test_unicode_letter_names_are_catalogued(self):
        decls = self._decls(
            "noncomputable def βHenselAssembledC (x₀ : F) : PowerSeries (𝕃 H) :=\n"
            "  sorry\n"
            "noncomputable def δ_ε_proximityGap {α : Type} : Prop :=\n"
            "  True\n"
            "def 𝕫 {R} {sz} (stmt : Statement R sz) : Fin sz.n → R :=\n"
            "  sorry\n"
        )
        self.assertEqual(
            [d["short_name"] for d in decls],
            ["βHenselAssembledC", "δ_ε_proximityGap", "𝕫"],
        )
        self.assertTrue(
            decls[0]["signature"].startswith("def βHenselAssembledC (x₀ : F)")
        )

    def test_dotted_unicode_name_is_not_truncated(self):
        # Regression guard: the dotted-component pattern must repeat its
        # continuation class, or `MCAUpperWitness.δStar_le` is cut to
        # `MCAUpperWitness.δS` with `tar_le` leaking into the signature.
        decls = self._decls(
            "theorem MCAUpperWitness.δStar_le {C : Set (ι → F)} : Prop :=\n"
            "  True\n"
            "theorem Vector.cast_take_append_cast_drop {γ : Type*} : Prop :=\n"
            "  True\n"
        )
        self.assertEqual(
            [d["name"] for d in decls],
            ["MCAUpperWitness.δStar_le", "Vector.cast_take_append_cast_drop"],
        )
        self.assertEqual(
            [d["short_name"] for d in decls],
            ["δStar_le", "cast_take_append_cast_drop"],
        )
        self.assertTrue(
            decls[0]["signature"].startswith(
                "theorem MCAUpperWitness.δStar_le {C : Set (ι → F)}"
            )
        )

    def test_universe_binder_dot_is_not_part_of_the_name(self):
        decls = self._decls(
            "abbrev ModuleCode.{u, v, w} (ι : Type u) (F : Type v) : Type w :=\n"
            "  sorry\n"
        )
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["short_name"], "ModuleCode")
        self.assertTrue(
            decls[0]["signature"].startswith("abbrev ModuleCode .{u, v, w}")
        )

    def test_plain_and_anonymous_declarations_unchanged(self):
        decls = self._decls(
            "def plain (x : Nat) : Nat := x\n"
            "instance : Inhabited Nat where\n"
            "  default := 0\n"
        )
        self.assertEqual(
            [d["short_name"] for d in decls], ["plain", "_anon_instance_2"]
        )
        self.assertEqual(decls[0]["signature"], "def plain (x : Nat) : Nat := x")


if __name__ == "__main__":
    unittest.main()
