"""The source-trust audit must scan the checkout root from a subdirectory.

The source roots are repository-relative pathspecs and worktree files
were read by those relative paths, so invoking the audit from a
subdirectory (``scripts/``, say) made ``git ls-files -- ArkLib`` match
nothing under that directory: the audit reported an empty inventory
and exited 0 instead of inventorying the tracked sources. The base-ref
scan had the same pathspec-relative-to-cwd trap.
"""
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "source_trust_audit", SCRIPTS / "source-trust-audit.py")
AUDIT = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = AUDIT
spec.loader.exec_module(AUDIT)


class SubdirectoryTests(unittest.TestCase):
    def test_tracked_sources_from_subdirectory(self):
        previous = Path.cwd()
        with tempfile.TemporaryDirectory() as directory:
            try:
                root = Path(directory)
                subprocess.run(["git", "init", "-q"], cwd=root, check=True)
                source = root / "ArkLib" / "Production.lean"
                source.parent.mkdir(parents=True)
                source.write_text("example : True := by sorry\n",
                                  encoding="utf-8")
                subprocess.run(["git", "add", "."], cwd=root, check=True)
                tree = subprocess.check_output(
                    ["git", "write-tree"], cwd=root, text=True).strip()
                os.chdir(root / "ArkLib")
                for ref in (None, tree):
                    with self.subTest(ref=ref):
                        self.assertEqual(
                            {path for path, _ in AUDIT.tracked_sources(ref)},
                            {"ArkLib/Production.lean"})
                        self.assertEqual(
                            AUDIT.counts(AUDIT.scan_tree(ref))["admission"], 1)
            finally:
                os.chdir(previous)


if __name__ == "__main__":
    unittest.main()
