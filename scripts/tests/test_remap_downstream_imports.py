"""Downstream import migration must see every spelling of a mapped module.

`--check` must also see a mapped import with a comment glued to its name.
"""
import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import remap_downstream_imports as remap

MAPPING = {"ArkLib.Old": "ArkLib.Extensions.Old"}


class RemapDownstreamImportsTests(unittest.TestCase):
    def test_plain_import_is_migrated(self):
        self.assertEqual(
            remap.remap_imports("import ArkLib.Old\n", MAPPING),
            "import ArkLib.Extensions.Old\n",
        )

    def test_escaped_components_name_the_same_module(self):
        for source in (
            "import «ArkLib».Old\n",
            "import ArkLib.«Old»\n",
            "public import all «ArkLib».«Old»\n",
        ):
            with self.subTest(source=source):
                self.assertIn("ArkLib.Extensions.Old", remap.remap_imports(source, MAPPING))
                self.assertNotIn("«", remap.remap_imports(source, MAPPING))

    def test_indented_import_is_migrated(self):
        self.assertEqual(
            remap.remap_imports("  import ArkLib.Old\n", MAPPING),
            "  import ArkLib.Extensions.Old\n",
        )

    def test_atomic_quoted_component_is_a_different_module(self):
        # `«ArkLib.Old»` is one name component, not the module `ArkLib.Old`.
        source = "import «ArkLib.Old»\n"
        self.assertEqual(remap.remap_imports(source, MAPPING), source)

    def test_comments_and_strings_are_preserved(self):
        source = "-- import ArkLib.Old\ndef text := \"import ArkLib.Old\"\n"
        self.assertEqual(remap.remap_imports(source, MAPPING), source)

    def test_interpolated_string_import_is_preserved(self):
        # The string literal inside the interpolation hole is data, not
        # an import command: masking every quote as a plain string ended
        # the literal at the hole's inner quote and rewrote the module
        # name inside it. The real import above it still migrates.
        source = (
            "import ArkLib.Old\n"
            'def text := s!"a {\n  f "import ArkLib.Old"} b"\n'
        )
        self.assertEqual(
            remap.remap_imports(source, MAPPING),
            "import ArkLib.Extensions.Old\n"
            'def text := s!"a {\n  f "import ArkLib.Old"} b"\n',
        )

    def test_remap_refuses_when_lexer_budget_is_exhausted(self):
        import extract_downstream_extensions as extractor
        from unittest.mock import patch

        with patch.object(extractor.lean_lexer, "explore",
                          return_value=([], True)):
            with self.assertRaises(ValueError):
                remap.remap_imports("import ArkLib.Old\n", MAPPING)

    def test_check_reports_an_escaped_stale_caller(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/integration").mkdir(parents=True)
            (root / "scripts/integration/downstream-extensions.json").write_text(
                json.dumps({"ArkLib.Old": "ProximityPrize.Extensions.Old"}))
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Canonical.lean"]}))
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Canonical.lean").write_text("import ArkLib.Old\n")
            (root / "ArkLib/Client.lean").write_text("import «ArkLib».Old\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "ArkLib"], cwd=root, check=True)
            out = io.StringIO()
            with patch.object(remap, "ROOT", root), \
                    patch.object(sys, "argv", ["remap", "--check"]), \
                    contextlib.redirect_stdout(out):
                self.assertEqual(remap.main(), 1)
            self.assertIn("ArkLib/Client.lean", out.getvalue())



class RemapCheckGluedCommentTests(unittest.TestCase):
    def _run_main(self, source, check=True, client_path="ArkLib/Client.lean"):
        """Run main() on one downstream file; return (exit code, stdout, path)."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/integration").mkdir(parents=True)
            (root / "scripts/integration/downstream-extensions.json").write_text(
                json.dumps({"ArkLib.Old": "ProximityPrize.Extensions.Old"}))
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Canonical.lean"]}))
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Canonical.lean").write_text("import ArkLib.Old\n")
            client = root / client_path
            client.parent.mkdir(parents=True, exist_ok=True)
            client.write_text(source)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "ArkLib"], cwd=root, check=True)
            out = io.StringIO()
            argv = ["remap", "--check"] if check else ["remap"]
            with patch.object(remap, "ROOT", root), \
                    patch.object(sys, "argv", argv), \
                    contextlib.redirect_stdout(out):
                code = remap.main()
            self.assertEqual((root / "ArkLib/Canonical.lean").read_text(), "import ArkLib.Old\n")
            return code, out.getvalue(), client.read_text()

    def test_extension_keeps_its_own_canonical_import(self):
        source = "import «ArkLib».Old -- shared implementation\n"
        for check in (True, False):
            with self.subTest(check=check):
                code, out, after = self._run_main(
                    source, check=check, client_path="ArkLib/Extensions/Old.lean")
                self.assertEqual(code, 0)
                self.assertEqual(after, source)
                self.assertNotIn("ArkLib/Extensions/Old.lean", out)

    def test_check_reports_glued_line_comment(self):
        code, out, _ = self._run_main("import ArkLib.Old--comment\n")
        self.assertEqual(code, 1)
        self.assertIn("ArkLib/Client.lean", out)

    def test_check_reports_glued_block_comment(self):
        code, out, _ = self._run_main("import ArkLib.Old/-c-/\n")
        self.assertEqual(code, 1)
        self.assertIn("ArkLib/Client.lean", out)

    def test_check_ignores_unmapped_module_with_glued_comment(self):
        # `ArkLib.Old.Extra` and atomic `«ArkLib.Old»` are different modules.
        source = "import ArkLib.Old.Extra--note\nimport «ArkLib.Old»--note\n"
        code, out, _ = self._run_main(source)
        self.assertEqual(code, 0)
        self.assertEqual(out, "")

    def test_migration_rewrites_glued_comment_spelling(self):
        code, _, after = self._run_main("import ArkLib.Old--comment\n", check=False)
        self.assertEqual(code, 0)
        self.assertEqual(after, "import ArkLib.Extensions.Old--comment\n")

    def test_strip_comment_suffix(self):
        self.assertEqual(remap.strip_comment_suffix("ArkLib.Old--note"), "ArkLib.Old")
        self.assertEqual(remap.strip_comment_suffix("ArkLib.Old/-c-/"), "ArkLib.Old")
        self.assertEqual(remap.strip_comment_suffix("ArkLib.Old"), "ArkLib.Old")


if __name__ == "__main__":
    unittest.main()
