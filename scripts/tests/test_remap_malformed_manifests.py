"""Malformed remap manifests must refuse, not drop the canonical guard.

A ``"files"`` value that is a string was passed to ``set()`` and became
its characters, so no canonical path matched and the migration rewrote
canonical upstream modules it promises never to touch. A missing
``"files"`` key, a non-object mapping, or a non-string mapping value
crashed with a bare KeyError/AttributeError traceback.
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


class MalformedManifestTests(unittest.TestCase):
    def run_main(self, mapping, upstream):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/integration").mkdir(parents=True)
            (root / "scripts/integration/downstream-extensions.json").write_text(
                json.dumps(mapping))
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps(upstream))
            (root / "ArkLib").mkdir()
            client = root / "ArkLib/Client.lean"
            client.write_text("import ArkLib.Old\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "ArkLib/Client.lean"],
                           cwd=root, check=True)
            with patch.object(remap, "ROOT", root), \
                    patch.object(sys, "argv", ["remap"]):
                with self.assertRaises(SystemExit) as caught:
                    remap.main()
            self.assertNotEqual(caught.exception.code, 0)
            return client.read_text()

    def test_files_as_string_keeps_canonical_guard(self):
        text = self.run_main(
            {"ArkLib.Old": "ProximityPrize.Extensions.Old"},
            {"files": "ArkLib/Client.lean"})
        self.assertEqual(text, "import ArkLib.Old\n")

    def test_empty_and_misspelled_canonical_inventory_refused(self):
        for files in ([], ["./ArkLib/Client.lean"], ["ArkLib/Typo.lean"]):
            with self.subTest(files=files):
                text = self.run_main({"ArkLib.Old": "ProximityPrize.Extensions.Old"},
                                     {"files": files})
                self.assertEqual(text, "import ArkLib.Old\n")

    def test_invalid_module_names_refused(self):
        for name in ("ArkLib..Module", "ArkLib/Old", "ArkLib.New\nimport ArkLib.Extra"):
            with self.subTest(name=name):
                self.run_main({"ArkLib.Old": name}, {"files": ["ArkLib/Client.lean"]})

    def test_missing_files_key_refuses(self):
        self.run_main({"ArkLib.Old": "ProximityPrize.Extensions.Old"}, {})

    def test_non_object_mapping_refuses(self):
        self.run_main(["ArkLib.Old"], {"files": []})

    def test_non_string_mapping_value_refuses(self):
        self.run_main({"ArkLib.Old": 7}, {"files": []})


if __name__ == "__main__":
    unittest.main()
