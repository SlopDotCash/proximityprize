"""update-style-exceptions.sh regenerates its own checkout, not the caller's.

The script cd-ed to `git rev-parse --show-toplevel` in the caller's cwd,
so invoking it from another repository truncated and regenerated that
repository's scripts/style-exceptions.txt instead of this checkout's.
"""

from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


def make_checkout(root, lint_line):
    (root / "scripts").mkdir(parents=True)
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    (root / "scripts" / "style-exceptions.txt").write_text("stale\n")
    lint = root / "scripts" / "lint-style.py"
    lint.write_text(f"#!/usr/bin/env python3\nprint({lint_line!r})\n")
    os.chmod(lint, 0o755)


class UpdateStyleOwnCheckout(unittest.TestCase):
    def test_invoked_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            own = root / "own"
            make_checkout(own, "ArkLib/Foo.lean : 1 : long-line")
            shutil.copy2(
                SCRIPTS / "update-style-exceptions.sh",
                own / "scripts" / "update-style-exceptions.sh",
            )
            caller = root / "caller"
            make_checkout(caller, "ArkLib/Decoy.lean : 1 : long-line")
            result = subprocess.run(
                ["bash", str(own / "scripts" / "update-style-exceptions.sh")],
                cwd=caller, capture_output=True, text=True,
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn(
                "ArkLib/Foo.lean",
                (own / "scripts" / "style-exceptions.txt").read_text(),
            )
            self.assertEqual(
                (caller / "scripts" / "style-exceptions.txt").read_text(), "stale\n"
            )


if __name__ == "__main__":
    unittest.main()
