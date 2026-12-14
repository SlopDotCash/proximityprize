"""The pr-scope canonical-remote warning must not be spoofed by a substring.

``check_base`` used to accept any remote URL containing the text
``Verified-zkEVM/ArkLib``, so a fork (or any other host) whose URL merely
embedded that path skipped the stale-base warning entirely.
"""
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "pr-scope.py"
SPEC = importlib.util.spec_from_file_location("pr_scope", SCRIPT)
assert SPEC and SPEC.loader
SCOPE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = SCOPE
SPEC.loader.exec_module(SCOPE)


class CanonicalRemoteTests(unittest.TestCase):
    def test_canonical_spellings_are_accepted(self):
        for url in (
            "https://github.com/Verified-zkEVM/ArkLib.git",
            "https://github.com/Verified-zkEVM/ArkLib",
            "https://github.com/verified-zkevm/arklib/",
            "git@github.com:Verified-zkEVM/ArkLib.git",
            "ssh://git@github.com/Verified-zkEVM/ArkLib.git",
            "git://github.com/Verified-zkEVM/ArkLib",
        ):
            with self.subTest(url=url):
                self.assertTrue(SCOPE.is_canonical_remote(url))

    def test_substring_spoofs_are_rejected(self):
        for url in (
            # Another host wearing the canonical path.
            "https://evil.example/Verified-zkEVM/ArkLib.git",
            # The canonical host, but a different repository whose name
            # merely starts with the canonical one.
            "https://github.com/Verified-zkEVM/ArkLib.evil",
            "https://github.com/Verified-zkEVM/ArkLib/extra",
            "https://github.com/someone/Verified-zkEVM/ArkLib",
            # Userinfo spoof: the real host is evil.example.
            "https://github.com@evil.example/Verified-zkEVM/ArkLib.git",
            "git@evil.example:Verified-zkEVM/ArkLib.git",
            # A local path is not the canonical remote either.
            "/tmp/Verified-zkEVM/ArkLib",
            "https://github.com/someone/ArkLib.git",
        ):
            with self.subTest(url=url):
                self.assertFalse(SCOPE.is_canonical_remote(url))

    def test_check_base_warns_for_a_spoofed_remote(self):
        def fake_git(*args, check=True):
            if args[:2] == ("remote", "get-url"):
                stdout = "https://evil.example/Verified-zkEVM/ArkLib.git\n"
                return subprocess.CompletedProcess(args, 0, stdout, "")
            return subprocess.CompletedProcess(args, 1 if args[0] == "rev-parse"
                                               and "MERGE_HEAD" in args else 0, "", "")

        with mock.patch.object(SCOPE, "git", side_effect=fake_git):
            warnings = SCOPE.check_base("origin/main")
        self.assertTrue(any("evil.example" in warning for warning in warnings))


if __name__ == "__main__":
    unittest.main()
