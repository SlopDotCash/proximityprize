"""A production hard link to a symlinked research file is still an alias.

``research_aliases`` recorded research inodes only for non-symlink
research files. When the research file itself was a symlink to a target
outside the research directory, a production hard link to that target
resolved outside ``ArkLib/Research`` and its inode matched nothing in
the map, so research content passed under a production name.
"""
import importlib.util
import os
from pathlib import Path
import sys
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
SCRIPT = SCRIPTS / "check-research-boundary.py"
spec = importlib.util.spec_from_file_location("check_research_boundary",
                                              SCRIPT)
BOUNDARY = importlib.util.module_from_spec(spec)
spec.loader.exec_module(BOUNDARY)


class ResearchBoundarySymlinkedResearchFileTests(unittest.TestCase):
    def test_hardlink_to_symlinked_research_target_is_an_alias(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            research = root / "ArkLib/Research"
            research.mkdir(parents=True)
            external = root / "external.lean"
            external.write_text("theorem secret : True := trivial\n",
                                encoding="utf-8")
            (research / "Secret.lean").symlink_to(external)
            os.link(external, root / "ArkLib/Alias.lean")
            (root / "ArkLib/Fine.lean").write_text(
                "theorem fine : True := trivial\n", encoding="utf-8")
            aliases = BOUNDARY.research_aliases(root)
            self.assertEqual(len(aliases), 1, aliases)
            self.assertIn("ArkLib/Alias.lean", aliases[0])
            self.assertIn("ArkLib/Research/Secret.lean", aliases[0])


if __name__ == "__main__":
    unittest.main()
