#!/usr/bin/env python3
"""pr-scope stale-module pattern: Unicode plain components, keyword quoting.

`ArkLib/βFoo.lean` required the quoted spelling only, so a live
`import ArkLib.βFoo` was missed; `ArkLib/have.lean` matched the invalid
plain spelling `ArkLib.have` instead of only `ArkLib.«have»`.
"""
import importlib.util
import re
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))
spec = importlib.util.spec_from_file_location(
    "pr_scope", SCRIPTS_DIR / "pr-scope.py")
pr_scope = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pr_scope)


class ModulePatternUnicodeTests(unittest.TestCase):
    def test_unicode_plain_component_matches_plain_import(self):
        pattern = pr_scope.module_pattern("ArkLib/\u03b2Foo.lean")
        self.assertIsNotNone(re.search(pattern, "import ArkLib.\u03b2Foo"))
        self.assertIsNotNone(
            re.search(pattern, "import ArkLib.\u00ab\u03b2Foo\u00bb"))

    def test_keyword_component_matches_only_quoted(self):
        pattern = pr_scope.module_pattern("ArkLib/have.lean")
        self.assertIsNotNone(
            re.search(pattern, "import ArkLib.\u00abhave\u00bb"))
        self.assertIsNone(re.search(pattern, "import ArkLib.have"))


if __name__ == "__main__":
    unittest.main()
