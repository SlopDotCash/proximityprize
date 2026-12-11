"""Regression tests for ``git ls-files`` parsing in ``LintStyle.lean``.

Without ``-z``, git C-quotes tracked paths containing non-ASCII, tab, or
newline bytes (e.g. ``"ArkLib/Tests/Caf\\303\\251.lean"``).  The quoted
form no longer ends in ``.lean``, so ``arkLibPaths`` silently dropped
such test modules from the lint scope and ``repositoryHygiene`` skipped
them in the executable-bit check (and compared quoted forms in the
case-collision check).  Both call sites must request NUL-terminated,
unquoted output and split on NUL.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

LINT_STYLE = Path(__file__).resolve().parents[1] / "LintStyle.lean"


@unittest.skipUnless(shutil.which("git"), "git not available")
class LintStyleLsFilesZTests(unittest.TestCase):
    def test_git_quotes_non_ascii_paths_without_z(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-z-") as tmp:
            root = Path(tmp)
            tests_dir = root / "ArkLib" / "Tests"
            tests_dir.mkdir(parents=True)
            (tests_dir / "Café.lean").write_text("x\n", encoding="utf-8")
            (tests_dir / "Plain.lean").write_text("x\n", encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)

            plain = subprocess.run(
                ["git", "ls-files", "--", "ArkLib/Tests"],
                cwd=root, check=True, capture_output=True, text=True)
            quoted = [line for line in plain.stdout.split("\n")
                      if line.endswith(".lean")]
            # The old parsing kept only Plain.lean: Café.lean is quoted
            # and its quoted form does not end in ".lean".
            self.assertEqual(quoted, ["ArkLib/Tests/Plain.lean"])

            nul = subprocess.run(
                ["git", "ls-files", "-z", "--", "ArkLib/Tests"],
                cwd=root, check=True, capture_output=True)
            paths = [p.decode("utf-8") for p in nul.stdout.split(b"\0")
                     if p.decode("utf-8").endswith(".lean")]
            self.assertEqual(
                sorted(paths),
                ["ArkLib/Tests/Café.lean", "ArkLib/Tests/Plain.lean"])

    def test_lint_style_requests_nul_terminated_ls_files(self):
        source = LINT_STYLE.read_text(encoding="utf-8")
        self.assertIn('#["ls-files", "-z", "--", "ArkLib/Tests"]', source)
        self.assertIn('#["ls-files", "--stage", "-z"]', source)
        self.assertEqual(source.count('splitOn "\\x00"'), 2)
        # No remaining newline-split ls-files parsing.
        self.assertNotIn('args := #["ls-files", "--", "ArkLib/Tests"]', source)
        self.assertNotIn('args := #["ls-files", "--stage"]', source)


if __name__ == "__main__":
    unittest.main()
