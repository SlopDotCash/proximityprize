import os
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


@unittest.skipIf(BASH is None, "bash is required")
class LintWhitespaceFailClosed(unittest.TestCase):
    """Enumeration and per-file tool failures must not pass vacuously.

    The loops were fed by process substitutions, whose exit status is
    never checked: a find that failed partway checked a partial list, a
    grep error on an unreadable file looked like "no trailing
    whitespace", and a perl failure in -i mode was masked by any later
    file succeeding. Stub tools simulate those failures (chmod cannot,
    when tests run as root).
    """

    def run_with_stubs(self, stubs, *args):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            scripts = root / "scripts"
            ark_lib = root / "ArkLib"
            scripts.mkdir(parents=True)
            ark_lib.mkdir()
            shutil.copyfile(SCRIPT, scripts / "lintWhitespace.sh")
            (ark_lib / "Clean.lean").write_text(
                "theorem clean : True := trivial\n", encoding="utf-8")
            (ark_lib / "Bad.lean").write_text(
                "theorem bad : True := trivial \n", encoding="utf-8")
            bindir = root / "bin"
            bindir.mkdir()
            for name, body in stubs.items():
                stub = bindir / name
                stub.write_text(body, encoding="utf-8")
                stub.chmod(0o755)
            env = dict(os.environ,
                       PATH=str(bindir) + os.pathsep + os.environ["PATH"])
            return subprocess.run(
                [BASH, str(scripts / "lintWhitespace.sh"), *args],
                cwd=root, env=env, capture_output=True, text=True,
                check=False)

    def test_failed_enumeration_fails_closed(self):
        # find emits only the clean file, then fails like GNU find on an
        # unreadable subdirectory: the partial list must not pass.
        result = self.run_with_stubs({"find":
            "#!/bin/sh\n"
            "printf 'ArkLib/Clean.lean\\000'\n"
            "echo \"find: 'ArkLib/Blocked': Permission denied\" >&2\n"
            "exit 1\n"})
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("Failed to enumerate", result.stderr)

    def test_grep_error_fails_closed(self):
        result = self.run_with_stubs({"grep":
            "#!/bin/sh\necho 'grep: unreadable' >&2\nexit 2\n"})
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("Failed to check", result.stderr)

    def test_perl_failure_in_fix_mode_is_not_masked(self):
        # Bad.lean is fixed first and perl fails on it; Clean.lean then
        # succeeds. The failure must still be reported.
        result = self.run_with_stubs({
            "find": "#!/bin/sh\n"
                    "printf 'ArkLib/Bad.lean\\000ArkLib/Clean.lean\\000'\n",
            "perl": "#!/bin/sh\n"
                    "case \"$*\" in *Bad.lean*) exit 1;; *) exit 0;; esac\n",
        }, "-i")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("Failed to fix", result.stderr)


if __name__ == "__main__":
    unittest.main()
