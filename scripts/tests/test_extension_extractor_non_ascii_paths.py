"""git_sources must inventory non-ASCII ArkLib paths.

Without ``-z``, ``git ls-tree`` C-quotes non-ASCII paths
(``"ArkLib/caf\\303\\251.lean"``), which fail the prefix/suffix test,
so such a module was silently absent from the upstream/downstream
inventory the extractor deduplicates against.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from extract_downstream_extensions import git_sources


class GitSourcesNonAsciiTests(unittest.TestCase):
    def test_non_ascii_module_is_inventoried(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "café.lean").write_text(
                "def x := 1\n", encoding="utf-8")
            (root / "ArkLib" / "Plain.lean").write_text(
                "def y := 1\n", encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            subprocess.run(
                ["git", "-c", "user.email=a@b", "-c", "user.name=a",
                 "commit", "-qm", "x"], cwd=root, check=True)
            _, sources = git_sources(root, "HEAD")
            self.assertEqual(sorted(sources),
                             ["ArkLib/Plain.lean", "ArkLib/café.lean"])
            self.assertIn("def x", sources["ArkLib/café.lean"])


if __name__ == "__main__":
    unittest.main()
