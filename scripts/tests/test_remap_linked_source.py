"""remap_downstream_imports must not rewrite through a linked source.

The migration promises canonical upstream modules are never rewritten, and
it skips canonical paths -- but a tracked downstream path that is a symlink
(or hard link) to a canonical file was read and written through the link,
rewriting the canonical module it points at.
"""

import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "remap_downstream_imports_linked", SCRIPT_DIR / "remap_downstream_imports.py")
remap = importlib.util.module_from_spec(spec)
spec.loader.exec_module(remap)


class LinkedDownstreamSource(unittest.TestCase):
    def fixture(self, link):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        (root / "scripts/integration").mkdir(parents=True)
        (root / "ArkLib").mkdir()
        (root / "scripts/integration/downstream-extensions.json").write_text(
            json.dumps({"Old.Module": "ArkLib.Extensions.Old.Module"}))
        (root / "scripts/arklib-upstream.json").write_text(
            json.dumps({"files": ["ArkLib/Canon.lean"]}))
        (root / "ArkLib/Canon.lean").write_text("import Old.Module\n")
        if link == "symlink":
            (root / "ArkLib/Down.lean").symlink_to("Canon.lean")
        elif link == "hardlink":
            os.link(root / "ArkLib/Canon.lean", root / "ArkLib/Down.lean")
        else:
            (root / "ArkLib/Down.lean").write_text("import Old.Module\n")
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "."], cwd=root, check=True)
        return root

    def run_main(self, root):
        with patch.object(remap, "ROOT", root), \
                patch.object(sys, "argv", ["remap_downstream_imports.py"]):
            return remap.main()

    def test_symlinked_downstream_source_is_refused(self):
        root = self.fixture("symlink")
        with self.assertRaises(SystemExit):
            self.run_main(root)
        self.assertEqual((root / "ArkLib/Canon.lean").read_text(),
                         "import Old.Module\n")

    def test_hard_linked_downstream_source_is_refused(self):
        root = self.fixture("hardlink")
        with self.assertRaises(SystemExit):
            self.run_main(root)
        self.assertEqual((root / "ArkLib/Canon.lean").read_text(),
                         "import Old.Module\n")

    def test_plain_downstream_source_still_migrates(self):
        root = self.fixture("plain")
        self.assertEqual(self.run_main(root), 0)
        self.assertEqual((root / "ArkLib/Down.lean").read_text(),
                         "import ArkLib.Extensions.Old.Module\n")
        self.assertEqual((root / "ArkLib/Canon.lean").read_text(),
                         "import Old.Module\n")


if __name__ == "__main__":
    unittest.main()
