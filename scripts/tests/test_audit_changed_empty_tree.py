"""A mistyped --tree must not produce a vacuous clean audit.

`--tree ArkLib/Nope/` matched no tracked Lean files, so the audit
covered zero modules, compiled nothing, and returned 0 -- a typo
silently narrowed the gate to nothing. A valid tree beside a mistyped
one narrowed it just as silently.
"""
import importlib.util
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "audit_empty_tree", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class EmptyTreeTests(unittest.TestCase):
    def fixture(self, tmp: str) -> Path:
        root = Path(tmp)
        source = root / "ArkLib" / "Research" / "A.lean"
        source.parent.mkdir(parents=True)
        source.write_text("def Foo : Nat := 1\n", encoding="utf-8")
        env = {"GIT_CONFIG_NOSYSTEM": "1", "HOME": tmp,
               "PATH": "/usr/bin:/bin:/usr/local/bin"}
        for args in (["init", "-q", "-b", "main"], ["add", "."],
                     ["-c", "user.name=Test",
                      "-c", "user.email=test@example.com",
                      "commit", "-qm", "fixture"]):
            result = subprocess.run(["git", *args], cwd=root, env=env,
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
        return root

    def run_audit(self, root: Path, trees) -> int:
        return audit.run(root, "HEAD", root / "lake", root / "work",
                         1, trees, 60)

    def test_equivalent_prefixes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.fixture(tmp)
            for tree in (".", "./ArkLib/Research/", str(root / "ArkLib")):
                with self.subTest(tree=tree):
                    self.assertEqual(self.run_audit(root, (tree,)), 0)

    def test_mistyped_tree_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.fixture(tmp)
            self.assertEqual(
                self.run_audit(root, ("ArkLib/Nope/",)), 2)

    def test_mistyped_tree_beside_valid_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.fixture(tmp)
            self.assertEqual(
                self.run_audit(
                    root, ("ArkLib/Research/", "ArkLib/Nope/")), 2)


if __name__ == "__main__":
    unittest.main()
