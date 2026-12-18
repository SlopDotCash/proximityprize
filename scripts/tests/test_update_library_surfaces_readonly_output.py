#!/usr/bin/env python3
"""A read-only generated surface must refuse before any surface is written.

`ArkLib/Extensions.lean` is written third, after `ArkLib.lean` and
`lakefile.toml`. A read-only Extensions umbrella is a plain unlinked
regular file, so the output-shape preflight passed it and the
PermissionError surfaced mid-write, leaving the first two surfaces
regenerated beside a stale third one -- the half-refreshed set the
preflight exists to prevent.
"""
import importlib.util
import json
import os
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


class ReadOnlyOutputTests(unittest.TestCase):
    @unittest.skipIf(hasattr(os, "geteuid") and os.geteuid() == 0,
                     "root can write read-only files")
    def test_read_only_extensions_umbrella_leaves_surfaces_unchanged(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            lakefile = surfaces.BEGIN + "\nold\n" + surfaces.END + "\n"
            (root / "lakefile.toml").write_text(lakefile)
            extensions = root / "ArkLib/Extensions.lean"
            extensions.write_text("sentinel\n")
            extensions.chmod(0o444)
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Base.lean"]}))
            outputs = [b"ArkLib/Base.lean\0ArkLib/Extensions.lean\0", ""]
            try:
                with patch.object(surfaces, "ROOT", root), patch.object(
                        surfaces.subprocess, "check_output",
                        side_effect=outputs):
                    with self.assertRaisesRegex(SystemExit, "not writable"):
                        surfaces.main()
            finally:
                extensions.chmod(0o644)
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            self.assertEqual((root / "lakefile.toml").read_text(), lakefile)
            self.assertEqual(extensions.read_text(), "sentinel\n")


if __name__ == "__main__":
    unittest.main()
