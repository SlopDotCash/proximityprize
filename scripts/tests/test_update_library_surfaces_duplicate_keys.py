"""A duplicated key in the upstream inventory must refuse, not pick the last.

Plain `json.loads` keeps the last duplicate silently, so a bad merge
leaving two `"files"` lists in `arklib-upstream.json` regenerated the
umbrellas and library ownership from whichever list happened to come
last. The consolidation check and the downstream-import remap already
reject duplicate keys in the manifests they read.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces_duplicate_keys",
    Path(__file__).parents[1] / "update-library-surfaces.py",
)
surfaces = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(surfaces)


class DuplicateInventoryKeys(unittest.TestCase):
    def test_duplicate_files_key_is_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                '{"files": ["ArkLib/Base.lean"],'
                ' "files": ["ArkLib/Base.lean"]}\n')
            outputs = [b"ArkLib/Base.lean\0", ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaises(SystemExit) as raised:
                    surfaces.main()
            self.assertIn("duplicate key", str(raised.exception))
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")


if __name__ == "__main__":
    unittest.main()
