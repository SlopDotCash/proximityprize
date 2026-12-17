"""An ArkLib with no Lean sources must not pass scripts/lintWhitespace.sh.

The script already refuses to run against the wrong tree, where ``find``
matched nothing and the check passed vacuously. An existing but empty
``ArkLib`` (a sparse or partial checkout) reached the same vacuous pass
in both check and fix mode.
"""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceNoSourcesTests(unittest.TestCase):
    def stage(self, root):
        (root / "scripts").mkdir(parents=True)
        (root / "ArkLib").mkdir()
        script = root / "scripts" / "lintWhitespace.sh"
        shutil.copyfile(SCRIPT, script)
        return script

    def test_empty_arklib_fails_in_check_and_fix_mode(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            script = self.stage(root)

            for args in ([], ["-i"]):
                result = subprocess.run(
                    [BASH, str(script), *args], cwd=root,
                    capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0,
                                    result.stdout + result.stderr)
                self.assertIn("No ArkLib/*.lean files found",
                              result.stdout + result.stderr)

    def test_clean_source_still_passes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            script = self.stage(root)
            (root / "ArkLib" / "Clean.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8")

            result = subprocess.run(
                [BASH, str(script)], cwd=root,
                capture_output=True, text=True)

            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
