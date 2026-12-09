"""Downstream import migration must see every spelling of a mapped module."""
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

    def test_check_reports_an_escaped_stale_caller(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/integration").mkdir(parents=True)
            (root / "scripts/integration/downstream-extensions.json").write_text(
                json.dumps({"ArkLib.Old": "ProximityPrize.Extensions.Old"}))
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": []}))
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Client.lean").write_text("import «ArkLib».Old\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "ArkLib/Client.lean"], cwd=root, check=True)
            out = io.StringIO()
            with patch.object(remap, "ROOT", root), \
                    patch.object(sys, "argv", ["remap", "--check"]), \
                    contextlib.redirect_stdout(out):
                self.assertEqual(remap.main(), 1)
            self.assertIn("ArkLib/Client.lean", out.getvalue())


if __name__ == "__main__":
    unittest.main()
