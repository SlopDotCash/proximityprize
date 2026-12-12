"""A malformed upstream manifest must fail consolidation, not traceback.

``check`` indexed the manifest directly: a missing ``revision`` or
``files`` key, a ``files`` string (which ``set()`` turned into its
characters), or a non-object adaptation entry crashed with a bare
KeyError/TypeError instead of a consolidation error naming the
manifest.
"""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "check_consolidation_malformed", SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)


class MalformedManifestTests(unittest.TestCase):
    def check_manifest(self, manifest):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                manifest if isinstance(manifest, str) else json.dumps(manifest))
            with patch.object(consolidation, "ROOT", root):
                errors, _counts = consolidation.check()
            return errors

    def test_malformed_manifests_are_errors(self):
        for manifest in (
                "not json", "[" * 2000 + "]" * 2000,
                {"revision": "a" * 40, "files": []},
                {"revision": "a" * 40, "files": ["ArkLib/../Foo.lean"]},
                {"revision": "--help", "files": ["ArkLib/Base.lean"]},
                [],
                {"files": []},
                {"revision": "a" * 40},
                {"revision": "a" * 40, "files": "ArkLib/Base.lean"},
                {"revision": 7, "files": []},
                {"revision": "a" * 40, "files": [],
                 "downstream_adaptations": ["ArkLib/Base.lean"]},
        ):
            with self.subTest(manifest=manifest):
                errors = self.check_manifest(manifest)
                self.assertTrue(
                    any("manifest" in error for error in errors), errors)


if __name__ == "__main__":
    unittest.main()
