"""Upstream inventory JSON with duplicate keys is malformed, not last-wins."""
import importlib.util
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces", SCRIPTS / "update-library-surfaces.py")
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)

BEGIN = MODULE.BEGIN
END = MODULE.END


class UpdateLibrarySurfacesDuplicateKeysTests(unittest.TestCase):
    def run_main(self, inventory_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "scripts").mkdir()
            (root / "ArkLib/Foo.lean").write_text("theorem foo : True := trivial\n")
            (root / "scripts/arklib-upstream.json").write_text(inventory_text)
            (root / "lakefile.toml").write_text(
                BEGIN + "\nold\n" + END + "\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "ArkLib/Foo.lean"], cwd=root,
                           check=True)
            original_root = MODULE.ROOT
            MODULE.ROOT = root
            try:
                return MODULE.main(())
            finally:
                MODULE.ROOT = original_root

    def test_duplicate_keys_are_refused(self):
        for inventory in (
            '{"files": ["ArkLib/Foo.lean"], "files": []}',
            '{"files": [], "files": ["ArkLib/Foo.lean"]}',
            '{"revision": "first", "revision": "second",'
            ' "files": ["ArkLib/Foo.lean"]}',
        ):
            with self.subTest(inventory=inventory):
                with self.assertRaisesRegex(SystemExit, "duplicate"):
                    self.run_main(inventory)

    def test_valid_inventory_still_generates(self):
        self.assertEqual(
            self.run_main('{"files": ["ArkLib/Foo.lean"]}'), 0)


if __name__ == "__main__":
    unittest.main()
