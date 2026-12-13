"""An empty downstream-extensions mapping must refuse, not pass silently.

The canonical ``"files"`` inventory already refuses an empty list, but an
empty mapping object passed validation: the substring filter then skipped
every downstream caller, so ``--check`` exited 0 and migration no-opped
even on a truncated downstream-extensions.json.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import remap_downstream_imports as remap


class EmptyMappingTests(unittest.TestCase):
    def run_main(self, argv):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/integration").mkdir(parents=True)
            (root / "scripts/integration/downstream-extensions.json").write_text(
                json.dumps({}))
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Canonical.lean"]}))
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Canonical.lean").write_text("import ArkLib.Old\n")
            client = root / "ArkLib/Client.lean"
            client.write_text("import ArkLib.Old\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(
                ["git", "add", "ArkLib/Canonical.lean", "ArkLib/Client.lean"],
                cwd=root, check=True)
            with patch.object(remap, "ROOT", root), \
                    patch.object(sys, "argv", argv):
                with self.assertRaises(SystemExit) as caught:
                    remap.main()
            self.assertIn("must map module names", str(caught.exception.code))
            return client.read_text()

    def test_empty_mapping_refuses_migration(self):
        self.assertEqual(self.run_main(["remap"]), "import ArkLib.Old\n")

    def test_empty_mapping_refuses_check(self):
        self.assertEqual(self.run_main(["remap", "--check"]),
                         "import ArkLib.Old\n")


if __name__ == "__main__":
    unittest.main()
