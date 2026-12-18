"""Duplicate keys in the inherited-source policy JSON must be refused.

Plain ``json.loads`` is last-wins, so ``{"exceptions": [],
"exceptions": [...]}`` silently enforced only the second spelling;
the same applied to ``revision``/``repository``/``files`` in the
upstream inventory.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
from forbidden_tokens import InheritedSourcePolicy  # noqa: E402


class DuplicatePolicyKeyTests(unittest.TestCase):
    def policy_with(self, baseline_text, inventory_text="{}"):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        (root / "scripts").mkdir()
        (root / "scripts/upstream-source-policy.json").write_text(
            baseline_text, encoding="utf-8")
        (root / "scripts/arklib-upstream.json").write_text(
            inventory_text, encoding="utf-8")
        return InheritedSourcePolicy(root)

    def test_duplicate_exceptions_key_refused(self):
        with self.assertRaises(SystemExit) as caught:
            self.policy_with(
                '{"exceptions": [], "exceptions": '
                '[{"file": "ArkLib/Foo.lean"}]}')
        self.assertIn("duplicate key", str(caught.exception))

    def test_duplicate_inventory_key_refused(self):
        with self.assertRaises(SystemExit) as caught:
            self.policy_with(
                "{}", '{"revision": "a", "revision": "b", "files": []}')
        self.assertIn("duplicate key", str(caught.exception))

    def test_well_formed_policy_still_read(self):
        policy = self.policy_with('{"exceptions": []}', '{"files": []}')
        self.assertEqual(policy.data, {"exceptions": []})
        self.assertEqual(policy.inventory, {"files": []})


if __name__ == "__main__":
    unittest.main()
