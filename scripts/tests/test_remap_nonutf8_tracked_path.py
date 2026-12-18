"""A tracked downstream path that is not valid UTF-8 is refused by name.

`main()` decoded the whole `git ls-files -z` listing strictly, so one
non-UTF-8 tracked `.lean` name crashed the migration with a
UnicodeDecodeError traceback instead of a refusal naming the path --
and no caller was checked or migrated at all.
"""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import remap_downstream_imports as remap


class RemapNonUtf8TrackedPathTests(unittest.TestCase):
    def test_non_utf8_tracked_path_is_refused_by_name(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/integration").mkdir(parents=True)
            (root / "scripts/integration/downstream-extensions.json").write_text(
                json.dumps({"ArkLib.Old": "ProximityPrize.Extensions.Old"}))
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Canonical.lean"]}))
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Canonical.lean").write_text("import ArkLib.Old\n")
            bad = os.fsencode(root / "ArkLib") + b"/Bad\xff.lean"
            with open(bad, "wb") as handle:
                handle.write(b"import ArkLib.Old\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "ArkLib"], cwd=root, check=True)
            with patch.object(remap, "ROOT", root), \
                    patch.object(sys, "argv", ["remap", "--check"]):
                with self.assertRaises(SystemExit) as caught:
                    remap.main()
            self.assertIn("not valid UTF-8", str(caught.exception))
            self.assertIn(r"Bad\xff.lean", str(caught.exception))
            self.assertEqual(
                (root / "ArkLib/Canonical.lean").read_text(),
                "import ArkLib.Old\n")


if __name__ == "__main__":
    unittest.main()
