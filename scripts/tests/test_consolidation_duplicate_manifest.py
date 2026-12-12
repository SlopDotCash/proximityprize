#!/usr/bin/env python3
"""Duplicate canonical inventory entries must fail the consolidation check.

`canonical = set(manifest["files"])` collapsed duplicates, so a manifest
listing the same canonical path twice passed the inventory comparison as
if it listed it once.
"""
import hashlib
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
    "check_consolidation_dup", SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)


class ConsolidationDuplicateManifestTests(unittest.TestCase):
    def test_duplicate_canonical_entries_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            content = "module\n"
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text(content)
            (root / "ArkLib.lean").write_text("module\npublic import ArkLib.Base\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(json.dumps({
                "revision": "a" * 40,
                "files": ["ArkLib/Base.lean", "ArkLib/Base.lean"],
            }))
            data = content.encode()
            blob = hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            with patch.object(consolidation, "ROOT", root), patch.object(
                    consolidation, "pinned_blobs",
                    return_value={"ArkLib/Base.lean": blob}):
                errors, _counts = consolidation.check()
            self.assertTrue(
                any("Duplicate canonical" in error for error in errors), errors)


if __name__ == "__main__":
    unittest.main()
