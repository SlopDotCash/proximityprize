"""Duplicate keys in the upstream source policy/inventory must be refused.

InheritedSourcePolicy read scripts/upstream-source-policy.json and
scripts/arklib-upstream.json with plain json.loads, which keeps the last
duplicate silently: a policy spelling "exceptions" twice exempted
declarations under the second list, and an inventory spelling
"revision" twice pinned whichever revision came last.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SPEC = importlib.util.spec_from_file_location(
    "forbidden_tokens_dup", SCRIPTS / "forbidden_tokens.py")
tokens = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(tokens)


class DuplicatePolicyKeysTests(unittest.TestCase):
    def policy(self, baseline=None, inventory=None):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "scripts").mkdir()
        if baseline is not None:
            (root / "scripts/upstream-source-policy.json").write_text(baseline)
        if inventory is not None:
            (root / "scripts/arklib-upstream.json").write_text(inventory)
        return tokens.InheritedSourcePolicy(root=root)

    def test_duplicate_exceptions_refused(self):
        with self.assertRaisesRegex(ValueError, "duplicate key 'exceptions'"):
            self.policy(baseline='{"exceptions": [], "exceptions": '
                                 '[{"file": "ArkLib/X.lean"}]}')

    def test_duplicate_inventory_revision_refused(self):
        with self.assertRaisesRegex(ValueError, "duplicate key 'revision'"):
            self.policy(inventory='{"revision": "aaa", "revision": "bbb", '
                                  '"files": []}')

    def test_well_formed_and_missing_still_load(self):
        policy = self.policy(baseline='{"exceptions": []}',
                             inventory='{"revision": "aaa", "files": []}')
        self.assertEqual(policy.data, {"exceptions": []})
        self.assertEqual(policy.inventory["revision"], "aaa")
        empty = self.policy()
        self.assertEqual((empty.data, empty.inventory), ({}, {}))


if __name__ == "__main__":
    unittest.main()
