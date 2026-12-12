"""Tracked paths with spaces or non-ASCII bytes must reach lint-style.py whole.

`lint-style.sh` selected the classic-extension files with a plain
`git ls-files` and piped them newline-delimited through `xargs`, so a
tracked `ArkLib/Has Space.lean` arrived as the two arguments
`ArkLib/Has` and `Space.lean`, and a non-ASCII name arrived in git's
quoted form (`"ArkLib/Caf\\303\\251.lean"`). Either way the real file
was never linted. The selection is now NUL-delimited end to end, as in
`update-style-exceptions.sh`, and paths stay as bytes so that a
non-UTF-8 filename (e.g. a raw 0xff byte) cannot crash the selector
with a `UnicodeDecodeError`.
"""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class LintStyleShSpacedPaths(unittest.TestCase):
    def test_spaced_and_non_ascii_paths_reach_the_linter_whole(self):
        with tempfile.TemporaryDirectory(prefix="lint-style-spaced-") as directory:
            root = Path(directory)

            def git(*args):
                subprocess.run(["git", "-C", str(root), *args], check=True,
                               capture_output=True, text=True)

            git("init", "-q")
            scripts = root / "scripts"
            scripts.mkdir()
            shutil.copy2(Path(__file__).resolve().parents[1] / "lint-style.sh",
                         scripts / "lint-style.sh")
            (scripts / "arklib-upstream.json").write_text('{"files": []}\n')
            stub = scripts / "lint-style.py"
            stub.write_text(
                "#!/usr/bin/env python3\n"
                "import json\n"
                "import sys\n"
                "with open('lint-argv.json', 'w', encoding='utf-8') as handle:\n"
                "    json.dump(sys.argv[1:], handle)\n"
            )
            stub.chmod(0o755)
            (root / "ArkLib").mkdir()
            for name in ("Foo.lean", "Has Space.lean", "Café.lean"):
                (root / "ArkLib" / name).write_text(
                    "theorem fixture : True := trivial\n", encoding="utf-8")
            git("add", "-A")
            # APFS rejects raw 0xff on disk. Track the same Lean blob under
            # that name in the index so the selector sees the original bytes.
            blob = subprocess.check_output(
                ["git", "rev-parse", ":ArkLib/Foo.lean"], cwd=root).strip()
            subprocess.run(
                ["git", "update-index", "-z", "--index-info"], cwd=root, check=True,
                input=b"100644 " + blob + b"\tArkLib/\xff.lean\0")

            result = subprocess.run(
                ["bash", "scripts/lint-style.sh"], cwd=root,
                capture_output=True, text=True, check=False)

            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            argv = json.loads((root / "lint-argv.json").read_text(encoding="utf-8"))
            # The stub records argv as decoded by Python (surrogateescape),
            # so the raw 0xff byte shows up as the lone surrogate \\udcff.
            self.assertEqual(
                sorted(argv),
                ["ArkLib/Café.lean", "ArkLib/Foo.lean", "ArkLib/Has Space.lean",
                 "ArkLib/\udcff.lean"],
            )


if __name__ == "__main__":
    unittest.main()
