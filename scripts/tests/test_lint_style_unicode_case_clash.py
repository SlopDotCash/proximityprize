"""lint-style.sh must report filenames clashing under Unicode lower-casing.

The case-clash check piped ``git ls-files`` through ``sort --ignore-case``
and ``uniq -D --ignore-case``. Git quotes non-ASCII paths as octal escapes
(``"ArkLib/\\303\\204.lean"`` for Ä), whose spelling differs from the ä
form, and sort/uniq fold ASCII only in the C locale, so ``ArkLib/Ä.lean``
beside ``ArkLib/ä.lean`` -- which collide on a case-insensitive filesystem
-- passed the check.

Each tree here stubs ``lint-style.py`` so only the shell checks run.
"""

import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "lint-style.sh"


@unittest.skipIf(BASH is None, "bash is required")
class LintStyleUnicodeCaseClash(unittest.TestCase):
    def run_lint(self, filenames):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            scripts = root / "scripts"
            scripts.mkdir()
            shutil.copyfile(SCRIPT, scripts / "lint-style.sh")
            stub = scripts / "lint-style.py"
            stub.write_text("#!/usr/bin/env python3\n", encoding="utf-8")
            stub.chmod(stub.stat().st_mode | stat.S_IXUSR)
            (scripts / "arklib-upstream.json").write_text(
                '{"files": []}\n', encoding="utf-8")
            library = root / "ArkLib"
            library.mkdir()
            for name in filenames:
                (library / name).write_text("", encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "-A"], check=True)
            return subprocess.run(
                [BASH, str(scripts / "lint-style.sh")],
                cwd=root,
                env=os.environ,
                capture_output=True,
                text=True,
                check=False,
            )

    def test_unicode_case_clash_is_reported(self):
        result = self.run_lint(["Ä.lean", "ä.lean"])
        self.assertEqual(result.returncode, 1,
                         result.stdout + result.stderr)
        self.assertIn("same lower-case form", result.stdout)
        self.assertIn("ArkLib/Ä.lean", result.stdout)
        self.assertIn("ArkLib/ä.lean", result.stdout)

    def test_ascii_case_clash_is_still_reported(self):
        result = self.run_lint(["Foo.lean", "foo.lean"])
        self.assertEqual(result.returncode, 1,
                         result.stdout + result.stderr)
        self.assertIn("ArkLib/Foo.lean", result.stdout)
        self.assertIn("ArkLib/foo.lean", result.stdout)

    def test_distinct_names_pass(self):
        result = self.run_lint(["Ä.lean", "Foo.lean"])
        self.assertEqual(result.returncode, 0,
                         result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
