"""The no-argument forbidden-token scan must not depend on the cwd.

`scan_plan([])` scanned `Path("ArkLib")` relative to the current directory
and `lakefile_paths([])` looked for `./lakefile.toml`, so running the
precheck from any subdirectory scanned zero files and reported clean
(exit 0, "0 allowlisted residual axiom(s)") — a fail-open for a CI gate
whose whole job is to reject laundering tokens.  The default scan is now
anchored at `--root` (default: the repository root) and a missing/empty
default ArkLib tree is an error, not a clean pass.
"""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "forbidden_tokens.py"
sys.path.insert(0, str(SCRIPT.parent))
import forbidden_tokens  # noqa: E402


class DefaultScanTest(unittest.TestCase):
    def test_default_scan_is_anchored_at_root_not_cwd(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "A.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8")
            (root / "ArkLib" / "Tests").mkdir()
            (root / "ArkLib" / "Tests" / "T.lean").write_text(
                "theorem t : True := trivial\n", encoding="utf-8")
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            elsewhere = root / "elsewhere"
            elsewhere.mkdir()
            import os
            cwd = os.getcwd()
            os.chdir(elsewhere)
            try:
                files, full, errors = forbidden_tokens.scan_plan([], root)
                lakefiles = forbidden_tokens.lakefile_paths([], root)
            finally:
                os.chdir(cwd)
            self.assertEqual(errors, [])
            self.assertTrue(full)
            self.assertEqual([f.name for f in files], ["A.lean"])
            self.assertEqual(lakefiles, [root / "lakefile.toml"])

    def test_missing_default_arklib_tree_is_an_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            files, full, errors = forbidden_tokens.scan_plan([], Path(tmp))
            self.assertEqual(files, [])
            self.assertTrue(errors, "empty default scan must not pass clean")

    def test_cli_from_subdirectory_still_scans_the_library(self):
        # A fixture root whose ArkLib contains a forbidden token: invoked
        # with no paths from an unrelated cwd, it must be rejected.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Bad.lean").write_text(
                "theorem bad : True := by native_decide\n", encoding="utf-8")
            (root / "manifest.txt").write_text("", encoding="utf-8")
            elsewhere = root / "elsewhere"
            elsewhere.mkdir()
            proc = subprocess.run(
                [sys.executable, str(SCRIPT), "--root", str(root),
                 "--allowlist", str(root / "manifest.txt")],
                capture_output=True, text=True, cwd=str(elsewhere),
                timeout=60)
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("native_decide", proc.stderr)


if __name__ == "__main__":
    unittest.main()
