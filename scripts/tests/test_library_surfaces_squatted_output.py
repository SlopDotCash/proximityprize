"""A squatted generated output must not leave half-written surfaces.

With ``ArkLib/Extensions.lean`` left as a directory, generation wrote
``ArkLib.lean`` and ``lakefile.toml`` first and only then crashed with
``IsADirectoryError`` -- the generated surfaces disagreed with each other
after a failed run, despite the validate-before-writing design.
"""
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


class LibrarySurfacesSquattedOutputTests(unittest.TestCase):
    def test_directory_on_generated_path_blocks_all_writes(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "ArkLib/Extensions.lean").mkdir()
            (root / "ArkLib.lean").write_text("sentinel\n")
            lakefile = surfaces.BEGIN + "\nold\n" + surfaces.END + "\n"
            (root / "lakefile.toml").write_text(lakefile)
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Base.lean"]}))
            outputs = [b"ArkLib/Base.lean\0", "", "", ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaises(SystemExit) as raised:
                    surfaces.main()
            self.assertIn("Extensions.lean", str(raised.exception))
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            self.assertEqual((root / "lakefile.toml").read_text(), lakefile)

            (root / "ArkLib/Extensions.lean").rmdir()
            (root / "ArkLib/Extensions.lean").hardlink_to(root / "ArkLib/Base.lean")
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaises(SystemExit):
                    surfaces.main()
            self.assertEqual((root / "ArkLib/Base.lean").read_text(), "module\n")
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")


if __name__ == "__main__":
    unittest.main()
