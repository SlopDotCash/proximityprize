"""The filename case-clash check in lint-style.sh sees non-ASCII names.

Plain `git ls-files` quotes non-ASCII paths as octal escapes, so the old
`sort --ignore-case | uniq -D --ignore-case` pipeline compared quoted
bytes: `ArkLib/\u00c4.lean` and `ArkLib/\u00e4.lean` differ in their
octal digits and never matched, although they have the same lower-case
form and clash on a case-insensitive filesystem.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class UnicodeCaseClash(unittest.TestCase):
    def test_non_ascii_case_clash_fails(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-test-") as directory:
            root = Path(directory)

            def git(*args):
                subprocess.run(["git", "-C", str(root), *args], check=True,
                               capture_output=True, text=True)

            git("init", "-q")
            git("config", "user.email", "test@example.com")
            git("config", "user.name", "test")
            git("config", "core.quotepath", "true")
            scripts = root / "scripts"
            scripts.mkdir()
            shutil.copy2(Path(__file__).resolve().parents[1] / "lint-style.sh",
                         scripts / "lint-style.sh")
            (scripts / "arklib-upstream.json").write_text('{"files": []}\n')
            stub = scripts / "lint-style.py"
            stub.write_text("#!/usr/bin/env python3\nimport sys\nsys.exit(0)\n")
            stub.chmod(0o755)
            (root / "ArkLib").mkdir()
            for name in ("Foo.lean", "\u00c4.lean", "\u00e4.lean"):
                (root / "ArkLib" / name).write_text(
                    "theorem foo : True := trivial\n", encoding="utf-8")
            if len(list((root / "ArkLib").glob("*.lean"))) != 3:
                self.skipTest("filesystem cannot hold both case variants")
            git("add", "-A")
            git("commit", "-qm", "init")

            result = subprocess.run(
                ["bash", "scripts/lint-style.sh"], cwd=root,
                capture_output=True, text=True, check=False)

            self.assertEqual(result.returncode, 1,
                             result.stdout + result.stderr)
            self.assertIn("same lower-case form", result.stdout)
            self.assertIn("\u00c4.lean", result.stdout)
            self.assertIn("\u00e4.lean", result.stdout)


if __name__ == "__main__":
    unittest.main()
