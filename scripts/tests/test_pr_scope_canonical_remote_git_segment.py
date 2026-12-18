"""A `.git` path segment must not spoof the pr-scope canonical remote.

`is_canonical_remote` stripped any trailing `.git`, so
`https://github.com/Verified-zkEVM/ArkLib/.git` -- a path inside a
different repository layout, not the canonical repository -- was
accepted and skipped the stale-base warning.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "pr-scope.py"
SPEC = importlib.util.spec_from_file_location("pr_scope_git_segment", SCRIPT)
assert SPEC and SPEC.loader
SCOPE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = SCOPE
SPEC.loader.exec_module(SCOPE)


class CanonicalRemoteGitSegmentTests(unittest.TestCase):
    def test_git_segment_is_not_the_canonical_repository(self):
        for url in (
            "https://github.com/Verified-zkEVM/ArkLib/.git",
            "https://github.com/Verified-zkEVM/ArkLib/.git/",
            "git@github.com:Verified-zkEVM/ArkLib/.git",
        ):
            with self.subTest(url=url):
                self.assertFalse(SCOPE.is_canonical_remote(url))

    def test_git_suffix_still_counts(self):
        self.assertTrue(SCOPE.is_canonical_remote(
            "https://github.com/Verified-zkEVM/ArkLib.git"))
        self.assertTrue(SCOPE.is_canonical_remote(
            "https://github.com/Verified-zkEVM/ArkLib.git/"))


if __name__ == "__main__":
    unittest.main()
