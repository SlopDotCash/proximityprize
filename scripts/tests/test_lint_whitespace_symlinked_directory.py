"""A symlinked directory under ArkLib must not hide sources from lintWhitespace."""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"
BASH = shutil.which("bash")


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceSymlinkedDirectory(unittest.TestCase):
    def test_trailing_whitespace_behind_a_symlinked_directory(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "ArkLib").mkdir()
            (root / "outside").mkdir()
            shutil.copyfile(SCRIPT, root / "scripts" / "lintWhitespace.sh")
            (root / "outside" / "Bad.lean").write_text(
                "theorem bad : True := trivial   \n", encoding="utf-8")
            (root / "ArkLib" / "Linked").symlink_to(
                root / "outside", target_is_directory=True)
            result = subprocess.run(
                [BASH, str(root / "scripts" / "lintWhitespace.sh")],
                capture_output=True, text=True)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Linked/Bad.lean", result.stdout)


if __name__ == "__main__":
    unittest.main()
