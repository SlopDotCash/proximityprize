"""Keep the migration aid's fail-closed preservation checks in the normal suite."""

from pathlib import Path
import sys
import tempfile
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import check_consolidation
import extract_downstream_extensions as extractor


class ExtensionExtractorTests(unittest.TestCase):
    def test_pruning_resolves_historical_mapping_without_rewriting_it(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / "ArkLib/Extensions/Probe.lean"
            target.parent.mkdir(parents=True)
            source = "def retained : Nat := 1\n"
            target.write_text(source)
            for module in ("ProximityPrize.Extensions.Probe", "ArkLib.Extensions.Probe"):
                with self.subTest(module=module):
                    mapping = {"ArkLib.Probe": module}
                    report = extractor.prune_exact(root, mapping, "reviewed", {})
                    self.assertEqual(report["summary"], {"files": 0, "commands": 0})
                    self.assertEqual(mapping, {"ArkLib.Probe": module})
                    self.assertEqual(target.read_text(), source)
                    self.assertFalse((root / "ProximityPrize").exists())

    def test_source_preservation_and_ambiguous_command_regressions(self):
        extractor.self_test()

    def test_doc_comment_body_starts_after_the_opener_token(self):
        """`/--` and `/-!` are tokens, so `/--/` does not close the comment.

        Lean starts the body after that token (`finishCommentBlock`). Closing at
        the slash reads the rest of a real doc comment as imports and commands.
        """
        for source in (
            "/--/ import ArkLib.Research.Fake -/\nimport ArkLib.Base\n",
            "/--/\nimport ArkLib.Research.Fake\n-/\nimport ArkLib.Base\n",
            "/-!/\nimport ArkLib.Research.Fake\n-/\nimport ArkLib.Base\n",
        ):
            with self.subTest(source=source):
                self.assertEqual(check_consolidation.imports(source), ["ArkLib.Base"])
        hidden = ("/--/\ntheorem ghost : False := by sorry\n"
                  "-/\ntheorem real : True := trivial\n")
        self.assertEqual(extractor.declaration_names(hidden), {"real"})
        attached = "/-- Kept. -/\ntheorem kept : True := trivial\n"
        command = next(c for c in extractor.parse_commands(attached) if c.kind == "theorem")
        self.assertIn("Kept.", attached[command.start:command.end])

    def test_mutual_blocks_do_not_pop_the_enclosing_namespace(self):
        """A `mutual ... end` block is its own scope in non-strict parsing.

        Without the mutual frame, each bare `end` popped one namespace
        level, so declarations after the block were recorded under the
        wrong fully-qualified name (live case: the five mutual blocks in
        `ArkLib/ToMathlib/GGR11EraseDecodeTree.lean` misnamed 89
        declarations in the public-declaration audit).
        """
        source = (
            "namespace InterleavedCode.GGR11\nnamespace EraseDecodeTree\n"
            "mutual\n  def leafCount : Nat := 0\nend\n"
            "theorem leafCount_leaf : True := True.intro\n"
            "end EraseDecodeTree\n"
            "theorem topLevel : True := True.intro\n"
            "end InterleavedCode.GGR11\n"
        )
        names = [c.full_name for c in extractor.parse_commands(source, strict=False)
                 if c.kind in extractor.DECL_KINDS]
        self.assertEqual(names, ["InterleavedCode.GGR11.EraseDecodeTree.leafCount_leaf",
                                 "InterleavedCode.GGR11.topLevel"])

    def promotion(self, downstream, upstream):
        old = next(c for c in extractor.parse_commands(downstream) if c.name == "interpolate")
        new = next(c for c in extractor.parse_commands(upstream) if c.name == "interpolate")
        return extractor.promoted_private_duplicate(
            downstream, old, {new.full_name: ("ArkLib/Canonical.lean", new)},
            {"ArkLib/Canonical.lean": upstream})

    def test_private_helper_promoted_to_identical_public_owner_is_reused(self):
        downstream = ("namespace ReedSolomon\nvariable (n : Nat)\n"
                      "private noncomputable def interpolate : Nat := n\nend ReedSolomon\n")
        upstream = ("module\n@[expose] public section\nnamespace ReedSolomon\n"
                    "variable (n : Nat)\nnoncomputable def interpolate : Nat := n\nend ReedSolomon\n")
        self.assertEqual(self.promotion(downstream, upstream)[0], "ArkLib/Canonical.lean")
        # Different signatures, bodies, namespaces, attributes, or context are
        # genuine review cases, even when a simple declaration name matches.
        for changed in (downstream.replace(":= n", ":= n + 1"),
                        downstream.replace(": Nat :=", ": Int :="),
                        downstream.replace("(n : Nat)", "(n : Nat) (extra : Nat)"),
                        downstream.replace("namespace ReedSolomon", "namespace Other")
                                  .replace("end ReedSolomon", "end Other"),
                        downstream.replace("private noncomputable", "@[simp] private noncomputable")):
            with self.subTest(source=changed):
                self.assertIsNone(self.promotion(changed, upstream))

    def test_local_named_declarations_are_not_private_promotions(self):
        downstream = "namespace N\nlocal def interpolate : Nat := 1\nend N\n"
        upstream = "namespace N\ndef interpolate : Nat := 1\nend N\n"
        self.assertIsNone(self.promotion(downstream, upstream))

    def test_removed_sealed_command_takes_its_entire_prefix_chain(self):
        source = ("namespace N\n"
                  "set_option maxHeartbeats 1000000 in\n"
                  "seal sDomain qMap_total_fiber normalizedW intermediateEvaluationPoly in\n"
                  "theorem moved : True := by trivial\n"
                  "section FoldStepLogic\n"
                  "theorem retained : True := by trivial\n"
                  "end FoldStepLogic\nend N\n")
        moved = next(c for c in extractor.parse_commands(source) if c.name == "moved")
        command = source[moved.start:moved.end]
        self.assertIn("set_option maxHeartbeats", command)
        self.assertIn("seal sDomain", command)
        retained = source[:moved.start] + source[moved.end:]
        self.assertNotIn("maxHeartbeats", retained)
        self.assertNotIn("seal ", retained)
        self.assertEqual(extractor.declaration_names(retained), {"N.retained"})
        self.assertIn("section FoldStepLogic", retained)

    def test_removed_name_brings_its_moved_canonical_owner_into_scope(self):
        modules = extractor.canonical_owner_modules("ArkLib/ReedSolomon.lean", [
            {"name": "ReedSolomon.weightConstraint",
             "upstream_owner": "ArkLib/ReedSolomon/Constrained.lean"},
            {"name": "ReedSolomon.otherMovedLemma",
             "upstream_owner": "ArkLib/ReedSolomon/Constrained.lean"}])
        self.assertEqual(modules, {"ArkLib.ReedSolomon", "ArkLib.ReedSolomon.Constrained"})

    def test_remap_imports_migrates_escaped_and_indented_imports(self):
        mapping = {"ArkLib.Old": "ArkLib.New"}
        for source in ("import ArkLib.Old\n",
                       "import «ArkLib».Old\n",
                       "import ArkLib.«Old»\n",
                       "  import ArkLib.Old\n",
                       "public import «ArkLib».Old\n"):
            with self.subTest(source=source):
                self.assertEqual(extractor.remap_imports(source, mapping),
                                 source.replace("«ArkLib».Old", "ArkLib.New")
                                       .replace("ArkLib.«Old»", "ArkLib.New")
                                       .replace("ArkLib.Old", "ArkLib.New"))
        # A quoted component containing a dot is one atomic name, not the
        # plain module, so it must not be rewritten.
        self.assertEqual(extractor.remap_imports("import «ArkLib.Old»\n", mapping),
                         "import «ArkLib.Old»\n")


if __name__ == "__main__":
    unittest.main()
