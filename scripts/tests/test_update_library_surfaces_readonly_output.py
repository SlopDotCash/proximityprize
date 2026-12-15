"""A read-only generated output must refuse before any surface is written.

The output precheck refused a directory or symlink squatting on a
generated path, but not a read-only regular file: ``ArkLib.lean`` was
already rewritten before the ``lakefile.toml`` write raised
``PermissionError``, leaving the generated surfaces disagreeing with
each other.
"""
import importlib.util
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces_readonly_output",
    Path(__file__).parents[1] / "update-library-surfaces.py",
)
surfaces = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(surfaces)


def make_root(root: Path) -> None:
    (root / "ArkLib").mkdir()
    (root / "ArkLib/Base.lean").write_text("module\n", encoding="utf-8")
    (root / "ArkLib.lean").write_text("sentinel\n", encoding="utf-8")
    (root / "ArkLib/Extensions.lean").write_text(
        "sentinel\n", encoding="utf-8")
    (root / "ArkLib/Downstream.lean").write_text(
        "sentinel\n", encoding="utf-8")
    (root / "scripts").mkdir()
    (root / "scripts/arklib-upstream.json").write_text(
        '{"files": ["ArkLib/Base.lean"]}\n', encoding="utf-8")
    (root / "lakefile.toml").write_text(
        surfaces.BEGIN + "\n" + surfaces.END + "\n", encoding="utf-8")


def run_main(root: Path) -> int:
    outputs = [b"ArkLib/Base.lean\0", "", "", ""]
    with patch.object(surfaces, "ROOT", root), patch.object(
            surfaces.subprocess, "check_output", side_effect=outputs):
        return surfaces.main()


class ReadonlyOutputTests(unittest.TestCase):
    @unittest.skipIf(hasattr(os, "geteuid") and os.geteuid() == 0,
                     "root can write read-only files")
    def test_readonly_lakefile_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            make_root(root)
            lakefile = root / "lakefile.toml"
            lakefile.chmod(0o444)
            try:
                with self.assertRaises(SystemExit) as raised:
                    run_main(root)
            finally:
                lakefile.chmod(0o644)
            self.assertIn("not writable: lakefile.toml",
                          str(raised.exception))
            self.assertEqual((root / "ArkLib.lean").read_text(
                encoding="utf-8"), "sentinel\n")
            self.assertEqual((root / "ArkLib/Extensions.lean").read_text(
                encoding="utf-8"), "sentinel\n")

    def test_writable_outputs_still_generate(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            make_root(root)
            self.assertEqual(run_main(root), 0)
            self.assertIn("public import ArkLib.Base",
                          (root / "ArkLib.lean").read_text(
                              encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
