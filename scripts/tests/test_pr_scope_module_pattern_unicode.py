#!/usr/bin/env python3
"""pr-scope stale-module pattern: Unicode plain components.

`ArkLib/βFoo.lean` required the quoted spelling only, so a live
`import ArkLib.βFoo` was missed. The pattern is consumed by `git grep -E`
(POSIX ERE, locale-dependent multibyte handling), so it is also checked
through `git grep` itself, in the ambient and the C locale. A tactic word
such as `rec` is a valid plain later component (`import ArkLib.rec`
parses), so it must keep matching its plain spelling.
"""
import importlib.util
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))
spec = importlib.util.spec_from_file_location(
    "pr_scope", SCRIPTS_DIR / "pr-scope.py")
pr_scope = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pr_scope)

LINES = [
    "import ArkLib.βFoo",
    "import ArkLib.«βFoo»",
    "import ArkLib.βFooBar",
    "import ArkLib.βFooγ",
    "import MyArkLib.βFoo",
]
EXPECTED = {1, 2}


def git_grep_lines(pattern: str, env: dict[str, str]) -> set[int]:
    with tempfile.TemporaryDirectory() as root:
        run = dict(cwd=root, env=env, capture_output=True, text=True,
                   encoding="utf-8")
        subprocess.run(["git", "init", "-q"], check=True, **run)
        Path(root, "a.lean").write_text("\n".join(LINES) + "\n", encoding="utf-8")
        subprocess.run(["git", "add", "a.lean"], check=True, **run)
        result = subprocess.run(
            ["git", "grep", "-n", "-E", "-e", pattern, "--", "."], **run)
        if result.returncode not in (0, 1):
            raise AssertionError(f"git grep failed: {result.stderr.strip()}")
        return {int(line.split(":")[1]) for line in result.stdout.splitlines()}


class ModulePatternUnicodeTests(unittest.TestCase):
    def test_unicode_plain_component_matches_plain_import(self):
        pattern = pr_scope.module_pattern("ArkLib/βFoo.lean")
        matched = {i for i, line in enumerate(LINES, 1) if re.search(pattern, line)}
        self.assertEqual(matched, EXPECTED)

    def test_unicode_plain_component_through_git_grep(self):
        pattern = pr_scope.module_pattern("ArkLib/βFoo.lean")
        for locale in (None, "C"):
            env = dict(os.environ)
            if locale is not None:
                env["LC_ALL"] = locale
            with self.subTest(locale=locale or "ambient"):
                self.assertEqual(git_grep_lines(pattern, env), EXPECTED)

    def test_tactic_word_component_keeps_plain_spelling(self):
        pattern = pr_scope.module_pattern("ArkLib/Foo/rec.lean")
        self.assertIsNotNone(re.search(pattern, "import ArkLib.Foo.rec"))
        self.assertIsNotNone(
            re.search(pattern, "import ArkLib.Foo.«rec»"))


if __name__ == "__main__":
    unittest.main()
