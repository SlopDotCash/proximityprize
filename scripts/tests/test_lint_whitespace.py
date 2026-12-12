import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lintWhitespace.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceCwd(unittest.TestCase):
    def make_repo(self, root):
        scripts = root / "scripts"
        ark_lib = root / "ArkLib"
        elsewhere = root / "elsewhere"
        scripts.mkdir(parents=True)
        ark_lib.mkdir()
        elsewhere.mkdir()
        script = scripts / "lintWhitespace.sh"
        shutil.copyfile(SCRIPT, script)
        bad = ark_lib / "Bad.lean"
        bad.write_text("theorem bad : True := trivial \n", encoding="utf-8")
        return script, bad, elsewhere

    def run_script(self, script, elsewhere, *args):
        return subprocess.run(
            [BASH, str(script), *args],
            cwd=elsewhere,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_check_from_outside_repo_root_still_scans(self):
        with tempfile.TemporaryDirectory() as tmp:
            script, _bad, elsewhere = self.make_repo(Path(tmp))
            result = self.run_script(script, elsewhere)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn("Trailing whitespace", result.stdout)

    def test_positional_arguments_are_refused_without_fixing(self):
        # A positional argument used to be silently ignored: `-i extra`
        # rewrote files, and a bare filename checked the whole tree.
        with tempfile.TemporaryDirectory() as tmp:
            script, bad, elsewhere = self.make_repo(Path(tmp))
            for args in (("extra",), ("-i", "extra"), ("--", "-i")):
                with self.subTest(args=args):
                    result = self.run_script(script, elsewhere, *args)
                    self.assertEqual(result.returncode, 1,
                                     result.stdout + result.stderr)
                    self.assertIn("Usage:", result.stderr)
                    self.assertEqual(
                        bad.read_text(encoding="utf-8"),
                        "theorem bad : True := trivial \n",
                    )

    def test_fix_from_outside_repo_root_still_fixes(self):
        with tempfile.TemporaryDirectory() as tmp:
            script, bad, elsewhere = self.make_repo(Path(tmp))
            result = self.run_script(script, elsewhere, "-i")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(
                bad.read_text(encoding="utf-8"),
                "theorem bad : True := trivial\n",
            )


if __name__ == "__main__":
    unittest.main()
