"""A missing ArkLib tree must fail the census, not read as zero holes.

`Path.rglob` on a nonexistent directory yields nothing, so before the fix
`--root <typo> --fail-on-holes` exited 0 with an all-zero summary (and
reported every baseline entry as retired) — the CI gate passed precisely
because it scanned nothing.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sorry_census

SCRIPTS = Path(__file__).resolve().parents[1]


class SorryCensusMissingRoot(unittest.TestCase):
    def test_census_rejects_root_without_arklib(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(FileNotFoundError):
                sorry_census.census(Path(directory))

    def test_census_rejects_nonexistent_root(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(FileNotFoundError):
                sorry_census.census(Path(directory) / "no-such-checkout")

    def test_fail_on_holes_gate_does_not_pass_on_missing_root(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(SCRIPTS / "sorry_census.py"),
                 "--root", str(Path(directory) / "no-such-checkout"),
                 "--fail-on-holes"],
                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("no ArkLib source tree", result.stderr)

    def test_empty_arklib_tree_is_still_a_valid_zero(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            self.assertEqual(sorry_census.census(root), [])


if __name__ == "__main__":
    unittest.main()
