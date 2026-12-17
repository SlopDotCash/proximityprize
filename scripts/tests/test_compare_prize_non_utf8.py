"""Non-UTF-8 names in an untrusted candidate repo must not crash the report."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
from compare_prize import TRACKS, compare


def build_repo(root: Path, score: bytes = b"12799\n") -> None:
    def git(*args):
        subprocess.check_call(
            ["git", "-C", str(root), *args], stdout=subprocess.DEVNULL)

    git("init", "-q")
    git("config", "user.email", "a@b.c")
    git("config", "user.name", "a")
    for track in TRACKS:
        directory = root / "ProximityPrize" / track
        directory.mkdir(parents=True)
        lower = track.endswith("Lower")
        (directory / "score.txt").write_bytes(score if lower else b"1\n")
        (directory / ("radius.txt" if lower else "unsafe-index.txt")).write_text(
            "1/2\n" if lower else "1\n", encoding="utf-8")
        (directory / "Solution.lean").write_text("-- x\n", encoding="utf-8")
    git("add", "-A")
    git("commit", "-qm", "base")


class ComparePrizeNonUtf8Tests(unittest.TestCase):
    def test_non_utf8_candidate_path_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            root = Path(tmp_name)
            build_repo(root)
            # Construct the tree entry directly. APFS rejects this byte
            # sequence as a filename, but Git accepts it in a tree object.
            blob = subprocess.check_output(
                ["git", "-C", tmp_name, "hash-object", "-w", "--stdin"], input=b"x").strip()
            subprocess.run(
                ["git", "-C", tmp_name, "update-index", "-z", "--index-info"],
                input=b"100644 " + blob + b"\tbad-\xff.lean\0", check=True)
            subprocess.check_call(
                ["git", "-C", tmp_name, "commit", "-qm", "candidate"],
                stdout=subprocess.DEVNULL)
            report = compare(root, ["HEAD~1", "HEAD"])
            outside = report["comparisons"][0]["outside_tracks"]
            self.assertEqual(outside, ["bad-\\xff.lean"])

    def test_non_utf8_metadata_is_a_clean_refusal(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            root = Path(tmp_name)
            build_repo(root, score=b"\xff\n")
            (root / "other.txt").write_text("x", encoding="utf-8")
            subprocess.check_call(
                ["git", "-C", tmp_name, "add", "-A"],
                stdout=subprocess.DEVNULL)
            subprocess.check_call(
                ["git", "-C", tmp_name, "commit", "-qm", "candidate"],
                stdout=subprocess.DEVNULL)
            with self.assertRaisesRegex(ValueError, "invalid score"):
                compare(root, ["HEAD~1", "HEAD"])


if __name__ == "__main__":
    unittest.main()
