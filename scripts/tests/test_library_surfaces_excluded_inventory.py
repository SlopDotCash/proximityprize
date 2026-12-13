"""The performance-excluded source must not be listed as canonical.

The inventory validation refused specialized (research/test/extension)
paths, but not the ``EXCLUDED`` source whose direct elaboration exceeds
the ordinary build budget and which no surface imports. Listing it in
``arklib-upstream.json`` made it canonical, so the generator imported it
into ``ArkLib.lean`` -- defeating the exclusion. It is now refused with
the same clean inventory error, before any surface is written.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces_excluded",
    Path(__file__).parents[1] / "update-library-surfaces.py",
)
surfaces = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(surfaces)

EXCLUDED = "ArkLib/ToMathlib/GHSZ02LargeNProof.lean"


class ExcludedInventoryTests(unittest.TestCase):
    def run_main(self, files):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib/ToMathlib").mkdir(parents=True)
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / EXCLUDED).write_text("module\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": files}))
            tracked = ("ArkLib/Base.lean\0" + EXCLUDED + "\0").encode()
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output",
                    side_effect=[tracked, ""]):
                with self.assertRaises(SystemExit) as raised:
                    surfaces.main()
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            return str(raised.exception)

    def test_excluded_source_refused_as_canonical(self):
        self.assertIn(EXCLUDED, surfaces.EXCLUDED)
        message = self.run_main(["ArkLib/Base.lean", EXCLUDED])
        self.assertIn("arklib-upstream.json", message)

    def test_excluded_source_alone_refused_as_canonical(self):
        message = self.run_main([EXCLUDED])
        self.assertIn("arklib-upstream.json", message)


if __name__ == "__main__":
    unittest.main()
