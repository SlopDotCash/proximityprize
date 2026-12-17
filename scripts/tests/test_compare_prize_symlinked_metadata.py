"""A symlinked claim file is not companion metadata.

`tree()` kept only the blob oid from `ls-tree`, so a candidate whose
`score.txt` and `radius.txt` are symlinks to targets named `12800`
and `1/2` was read as that exact score and radius: a symlink blob
holds the target path text, and that pair passes the spot check.
The same applied to `Solution.lean`, and a symlinked helper counted
toward `unique_lean_blobs`.
"""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare_prize import TRACKS, compare


class SymlinkedMetadataTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)

        def git(*args):
            return subprocess.check_output(
                ["git", "-C", self.tmp.name, "-c", "user.name=Test",
                 "-c", "user.email=test@example.org",
                 "-c", "commit.gpgsign=false",
                 "-c", "core.hooksPath=/dev/null", *args],
                text=True,
            ).strip()

        self.git = git
        git("init", "-q")
        for track, n in TRACKS.items():
            folder = self.repo / "ProximityPrize" / track
            folder.mkdir(parents=True)
            (folder / "Solution.lean").write_text("-- baseline")
            (folder / "score.txt").write_text("12800")
            if track.endswith("Lower"):
                (folder / "radius.txt").write_text("1/2")
            else:
                (folder / "unsafe-index.txt").write_text(str(n // 2))
        self.base = self.snapshot()
        self.folder = self.repo / "ProximityPrize" / "SubmissionLower"

    def snapshot(self):
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def candidate(self):
        self.git("checkout", "-q", "--detach", self.base)

    def replace_with_symlink(self, name, target):
        path = self.folder / name
        path.unlink()
        os.symlink(target, path)

    def test_symlinked_score_and_radius_are_refused(self):
        self.candidate()
        self.replace_with_symlink("score.txt", "12800")
        self.replace_with_symlink("radius.txt", "1/2")
        head = self.snapshot()
        with self.assertRaises(ValueError):
            compare(self.repo, [self.base, head])

    def test_symlinked_solution_is_refused(self):
        self.candidate()
        self.replace_with_symlink("Solution.lean", "elsewhere.lean")
        head = self.snapshot()
        with self.assertRaises(ValueError):
            compare(self.repo, [self.base, head])

    def test_symlinked_helper_is_not_a_unique_lean_blob(self):
        self.candidate()
        (self.folder / "Solution.lean").write_text("import Helper")
        os.symlink("elsewhere.lean", self.folder / "Helper.lean")
        head = self.snapshot()
        row = compare(self.repo, [self.base, head])["comparisons"][0]
        self.assertEqual(row["unique_lean_blobs"], 1)


if __name__ == "__main__":
    unittest.main()
