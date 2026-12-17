"""A malformed upstream inventory must refuse cleanly, not traceback.

`{"files": "ArkLib/Base.lean"}` was iterated character by character and
reported as dozens of missing one-letter files; a missing `files` key or
non-UTF-8 inventory tracebacked. A non-UTF-8 tracked filename likewise
tracebacked in the `git ls-files` decode.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces_inventory",
    Path(__file__).parents[1] / "update-library-surfaces.py",
)
surfaces = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(surfaces)


class InventoryTests(unittest.TestCase):
    def run_main(self, inventory: bytes, tracked=b"ArkLib/Base.lean\0"):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_bytes(inventory)
            outputs = [tracked, ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaises(SystemExit) as raised:
                    surfaces.main()
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            return str(raised.exception)

    def test_files_string_is_not_iterated_by_character(self):
        message = self.run_main(json.dumps(
            {"files": "ArkLib/Base.lean"}).encode())
        self.assertIn("arklib-upstream.json", message)

    def test_missing_files_key_refused_cleanly(self):
        message = self.run_main(b"{}")
        self.assertIn("arklib-upstream.json", message)

    def test_inventory_paths_must_be_unique_canonical_lean_sources(self):
        for files in ([], ["ArkLib/Base.lean"] * 2, ["ArkLib/../Base.lean"],
                      ["ArkLib//Base.lean"], ["ArkLib/Tests/Base.lean"],
                      ["ArkLib/Extensions.lean"], ["ArkLib/Base.md"]):
            with self.subTest(files=files):
                message = self.run_main(json.dumps({"files": files}).encode())
                self.assertIn("arklib-upstream.json", message)

    def test_non_utf8_inventory_refused_cleanly(self):
        message = self.run_main(b'{"files": ["\xff"]}')
        self.assertIn("arklib-upstream.json", message)

    def test_non_utf8_tracked_filename_refused_cleanly(self):
        message = self.run_main(
            json.dumps({"files": ["ArkLib/Base.lean"]}).encode(),
            tracked=b"ArkLib/B\xffse.lean\0")
        self.assertIn("UTF-8", message)


if __name__ == "__main__":
    unittest.main()
