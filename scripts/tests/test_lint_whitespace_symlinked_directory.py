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
                capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("ArkLib/Linked/Bad.lean", result.stdout)


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceBoundaries(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "repo"
        self.tree = self.root / "ArkLib"
        self.tree.mkdir(parents=True)
        self.script = self.root / "scripts" / SCRIPT.name
        self.script.parent.mkdir()
        shutil.copyfile(SCRIPT, self.script)
        self.sources = self.root / "sources"
        self.sources.mkdir()
        self.source = self.sources / "Bad.lean"
        self.source.write_bytes(b"def value := 1  \n")
        self.link = self.tree / "Linked"

    def lint(self, *args):
        return subprocess.run([BASH, self.script, *args], capture_output=True,
                              text=True, timeout=10)

    def test_fix_refuses_linked_directory_before_editing_any_file(self):
        plain = self.tree / "Plain.lean"
        plain.write_bytes(self.source.read_bytes())
        self.link.symlink_to(self.sources, target_is_directory=True)
        result = self.lint("-i")
        self.assertEqual(result.returncode, 1, result)
        self.assertIn("symlink", result.stderr)
        self.assertEqual(self.source.read_bytes(), b"def value := 1  \n")
        self.assertEqual(plain.read_bytes(), self.source.read_bytes())

    def test_linked_file_is_checked_but_never_replaced(self):
        file = self.tree / "File.lean"
        file.symlink_to(self.source)
        self.assertIn("ArkLib/File.lean", self.lint().stdout)
        self.assertEqual(self.lint("-i").returncode, 1)
        self.assertTrue(file.is_symlink())
        self.assertEqual(self.source.read_bytes(), b"def value := 1  \n")

    def test_nested_escape_is_rejected_before_reading_or_writing(self):
        external = self.root.parent / "external"
        external.mkdir()
        secret = external / "Private.lean"
        secret.write_bytes(b"private data  \n")
        self.link.symlink_to(self.sources, target_is_directory=True)
        (self.sources / "escape").symlink_to(external, target_is_directory=True)
        for args in [(), ("-i",)]:
            result = self.lint(*args)
            self.assertEqual(result.returncode, 1, result)
            self.assertNotIn("private data", result.stdout)
            self.assertIn("symlink", result.stderr)
            self.assertEqual(secret.read_bytes(), b"private data  \n")

    def test_directory_cycle_fails_closed(self):
        self.link.symlink_to(self.tree, target_is_directory=True)
        for args in [(), ("-i",)]:
            result = self.lint(*args)
            self.assertEqual(result.returncode, 1, result)
            self.assertIn("symlink", result.stderr)

    def test_broken_link_fails_closed(self):
        self.link.symlink_to(self.sources / "missing")
        result = self.lint()
        self.assertEqual(result.returncode, 1, result)
        self.assertIn("symlink", result.stderr)

    def test_clean_linked_directory_passes_with_unusual_filename(self):
        self.source.write_bytes(b"def value := 1\n")
        self.source.rename(self.sources / "odd name\n.lean")
        self.link.symlink_to(self.sources, target_is_directory=True)
        result = self.lint()
        self.assertEqual(result.returncode, 0, result)

    def test_repeated_directory_is_scanned_once(self):
        self.link.symlink_to(self.sources, target_is_directory=True)
        (self.tree / "Second").symlink_to(self.sources, target_is_directory=True)
        result = self.lint()
        self.assertEqual(result.returncode, 1, result)
        self.assertEqual(result.stdout.count("Bad.lean"), 1)


if __name__ == "__main__":
    unittest.main()
