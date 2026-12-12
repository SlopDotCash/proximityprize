"""A missing ArkLib tree must fail the census, not overwrite it with zeros.

`Path.rglob` on a nonexistent directory yields nothing, so before the fix
`--root <typo>` exited 0 and wrote a JSON (and, with `--wiki-out`, a wiki
ledger) claiming total 0 — silently erasing the real census.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census

SCRIPTS = Path(__file__).resolve().parents[1]


class ResidualCensusMissingRoot(unittest.TestCase):
    def test_collect_rejects_root_without_arklib(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(FileNotFoundError):
                residual_census.collect(Path(directory))

    def test_cli_fails_and_writes_nothing_on_missing_root(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            out = root / "census.json"
            out.write_text("previous census\n", encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPTS / "residual_census.py"),
                 "--root", str(root / "no-such-checkout"),
                 "--out", str(out)],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("no ArkLib source tree", result.stderr)
            self.assertEqual(out.read_text(encoding="utf-8"), "previous census\n")

    def test_empty_arklib_tree_is_still_a_valid_zero(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            self.assertEqual(residual_census.collect(root), ([], [], []))


if __name__ == "__main__":
    unittest.main()
