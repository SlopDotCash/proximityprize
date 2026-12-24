"""An allowed layout root tracked as one entry is inside the layout.

``git ls-files`` lists a submodule/gitlink (or a symlink) at a
repository root as the single component itself, with no children.
``violations`` only consulted ``DIRECTORIES`` for multi-component
paths and judged a lone ``website``/``scripts``/``ArkLib`` entry
against ``FILES`` alone, reporting the documented root as outside
the layout it defines.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

spec = importlib.util.spec_from_file_location(
    "check_layout", Path(__file__).resolve().parents[1] / "check-layout.py")
check_layout = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = check_layout
spec.loader.exec_module(check_layout)


class CheckLayoutDirectoryRootTests(unittest.TestCase):
    def test_directory_roots_as_single_entries_pass(self):
        self.assertEqual(
            check_layout.violations(
                ["website", "scripts", "ArkLib", ".github", "docs"]),
            [])

    def test_other_single_entries_still_fail(self):
        self.assertEqual(
            check_layout.violations(["evil", "README.md", "notes.txt"]),
            ["evil", "notes.txt"])

    def test_nested_paths_unchanged(self):
        self.assertEqual(
            check_layout.violations(
                ["website/index.html", "evil/x.lean", "ArkLib/Foo.lean"]),
            ["evil/x.lean"])


if __name__ == "__main__":
    unittest.main()
