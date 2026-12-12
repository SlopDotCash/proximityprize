"""A hard-linked production module must not alias a research source.

``research_aliases`` only recognised symlinks, so a production ``.lean``
file hard-linked to a research file — the same inode, containing no
research import for the scan to reject — passed the boundary check while
Lean resolves it as an ordinary production module with research content.
"""
import importlib.util
import os
import sys
from pathlib import Path
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SCRIPT = SCRIPTS / "check-research-boundary.py"
spec = importlib.util.spec_from_file_location("check_research_boundary",
                                              SCRIPT)
BOUNDARY = importlib.util.module_from_spec(spec)
spec.loader.exec_module(BOUNDARY)


class ResearchBoundaryHardlinkTests(unittest.TestCase):
    def test_symlink_to_external_hard_link_is_an_alias(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            research = root / "ArkLib/Research"
            research.mkdir(parents=True)
            source = research / "Secret.lean"
            source.write_text("def hidden := 1\n")
            intermediate = root / "scratch"
            intermediate.hardlink_to(source)
            (root / "ArkLib/Alias.lean").symlink_to(intermediate)
            aliases = BOUNDARY.research_aliases(root)
            self.assertEqual(len(aliases), 1)
            self.assertIn("ArkLib/Research/Secret.lean", aliases[0])

    def test_hardlinked_production_module_is_an_alias(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            research = root / "ArkLib/Research"
            research.mkdir(parents=True)
            secret = research / "Secret.lean"
            secret.write_text("theorem secret : True := trivial\n",
                              encoding="utf-8")
            (root / "ArkLib/Fine.lean").write_text(
                "theorem fine : True := trivial\n", encoding="utf-8")
            os.link(secret, root / "ArkLib/Alias.lean")
            aliases = BOUNDARY.research_aliases(root)
            self.assertEqual(len(aliases), 1, aliases)
            self.assertIn("ArkLib/Alias.lean", aliases[0])
            self.assertIn("ArkLib/Research/Secret.lean", aliases[0])


if __name__ == "__main__":
    unittest.main()
