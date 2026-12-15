"""Upstream policy/inventory JSON with duplicate keys is refused."""
import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SPEC = importlib.util.spec_from_file_location(
    "forbidden_tokens", SCRIPTS / "forbidden_tokens.py")
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class ForbiddenPolicyDuplicateKeysTests(unittest.TestCase):
    def load_policy(self, root, baseline_text, inventory_text):
        scripts = root / "scripts"
        scripts.mkdir(exist_ok=True)
        (scripts / "upstream-source-policy.json").write_text(
            baseline_text, encoding="utf-8")
        (scripts / "arklib-upstream.json").write_text(
            inventory_text, encoding="utf-8")
        return MODULE.InheritedSourcePolicy(root)

    def test_duplicate_keys_are_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cases = (
                ('{"exceptions": [], "exceptions": [{"file": "ArkLib/Foo.lean",'
                 ' "declaration": "foo", "kind": "vacuous_true_theorem"}]}',
                 '{"revision": "abc", "files": []}'),
                ('{"exceptions": [{"file": "ArkLib/Foo.lean",'
                 ' "file": "ArkLib/Bar.lean", "declaration": "foo",'
                 ' "kind": "vacuous_true_theorem"}]}',
                 '{"revision": "abc", "files": []}'),
                ('{"exceptions": []}',
                 '{"revision": "abc", "revision": "def", "files": []}'),
            )
            for baseline, inventory in cases:
                with self.assertRaisesRegex(ValueError, "duplicate"):
                    self.load_policy(root, baseline, inventory)

    def test_valid_policy_still_loads(self):
        with tempfile.TemporaryDirectory() as tmp:
            policy = self.load_policy(
                Path(tmp), '{"exceptions": []}',
                '{"revision": "abc", "files": []}')
            self.assertEqual(policy.data, {"exceptions": []})
            self.assertEqual(policy.inventory["revision"], "abc")


if __name__ == "__main__":
    unittest.main()
