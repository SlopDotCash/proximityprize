"""Duplicate JSON keys in the upstream manifest must fail the check.

Plain ``json.loads`` keeps the last duplicate silently, so a manifest
carrying two ``revision`` or ``files`` values validated as whichever
came last while other readers may take either. The kb generated-file
check, the downstream-import remap, the warning-log inventory and the
build-timing metadata loader already reject duplicate keys.
"""
import hashlib
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "check_consolidation_dup_key", SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)


def run_check(manifest_text):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        content = "module\n"
        (root / "ArkLib").mkdir()
        (root / "ArkLib/Base.lean").write_text(content)
        (root / "ArkLib.lean").write_text(
            "module\npublic import ArkLib.Base\n")
        (root / "scripts").mkdir()
        (root / "scripts/arklib-upstream.json").write_text(manifest_text)
        data = content.encode()
        blob = hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        with patch.object(consolidation, "ROOT", root), patch.object(
                consolidation, "pinned_blobs",
                return_value={"ArkLib/Base.lean": blob}):
            return consolidation.check()


class ConsolidationDuplicateJsonKeyTests(unittest.TestCase):
    def test_duplicate_top_level_keys_fail(self):
        revision = "a" * 40
        errors, _counts = run_check(
            '{"revision": "bogus", "revision": "' + revision + '", '
            '"files": ["ArkLib/Nope.lean"], "files": ["ArkLib/Base.lean"]}')
        self.assertTrue(any("duplicate key" in error for error in errors),
                        errors)

    def test_duplicate_nested_keys_fail(self):
        revision = "a" * 40
        errors, _counts = run_check(
            '{"revision": "' + revision + '", "files": ["ArkLib/Base.lean"], '
            '"downstream_adaptations": [{"path": "ArkLib/Base.lean", '
            '"path": "ArkLib/Base.lean"}]}')
        self.assertTrue(any("duplicate key" in error for error in errors),
                        errors)

    def test_plain_manifest_still_passes(self):
        revision = "a" * 40
        errors, _counts = run_check(
            '{"revision": "' + revision + '", '
            '"files": ["ArkLib/Base.lean"]}')
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
