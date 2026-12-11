import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces",
    Path(__file__).parents[1] / "update-library-surfaces.py",
)
surfaces = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(surfaces)


class UpdateLibrarySurfacesTests(unittest.TestCase):
    def test_missing_lakefile_markers_leave_generated_files_unchanged(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            (root / "lakefile.toml").write_text("no markers\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Base.lean"]}))
            outputs = [b"ArkLib/Base.lean\0", ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaises(SystemExit):
                    surfaces.main()
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            self.assertEqual((root / "lakefile.toml").read_text(), "no markers\n")

    def test_valid_lakefile_markers_generate_surfaces(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "lakefile.toml").write_text(
                surfaces.BEGIN + "\nold\n" + surfaces.END + "\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Base.lean"]}))
            outputs = [b"ArkLib/Base.lean\0", "", "", ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                self.assertEqual(surfaces.main(), 0)
            self.assertIn("public import ArkLib.Base",
                          (root / "ArkLib.lean").read_text())
            lakefile = (root / "lakefile.toml").read_text()
            self.assertIn(surfaces.BEGIN, lakefile)
            self.assertIn(surfaces.END, lakefile)
            self.assertIn("ArkLibExtensions", lakefile)
            self.assertTrue((root / "ArkLib/Downstream.lean").is_file())


if __name__ == "__main__":
    unittest.main()
