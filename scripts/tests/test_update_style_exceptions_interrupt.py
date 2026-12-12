"""Interrupting style-baseline regeneration must not lose the baseline.

update-style-exceptions.sh truncates scripts/style-exceptions.txt in
place while lint-style.py runs (so the linter reports every current
violation), keeping the original only in a mktemp backup.  Its EXIT
trap used to delete that backup unconditionally, so Ctrl-C / SIGTERM
during the long lint pass -- or a failing awk/sort/mv under `set -e`
after it -- left an empty baseline and no copy of the original.
"""
import os
import shutil
import signal
import subprocess
import tempfile
import time
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
BASH = shutil.which("bash")
GIT = shutil.which("git")

ORIGINAL = (
    "ArkLib/Data/CodingTheory/ProximityGap/Old.lean : line 8 : ERR_TAC : old\n"
    "ArkLib/Data/CodingTheory/ProximityGap/Older.lean : line 9 : ERR_LIN : older\n"
)

LINT_STUB = """#!/usr/bin/env python3
import os
import sys
import time

mode = os.environ.get("LINT_STUB_MODE", "ok")
if mode == "sleep":
    time.sleep(30)
elif mode == "fail":
    # xargs maps a 255 exit to 124, outside the 0/1/123 statuses the
    # script accepts, so this exercises its restore-on-failure path.
    sys.exit(255)
else:
    print(
        "ArkLib/Data/CodingTheory/ProximityGap.lean"
        " : line 1 : ERR_LIN : Line has more than 100 characters"
    )
    sys.exit(1)
"""


@unittest.skipIf(BASH is None or GIT is None, "bash and git are required")
class UpdateStyleExceptionsInterruptTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="style-baseline-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        shutil.copyfile(
            SCRIPTS_DIR / "update-style-exceptions.sh",
            scripts / "update-style-exceptions.sh",
        )
        stub = scripts / "lint-style.py"
        stub.write_text(LINT_STUB, encoding="utf-8")
        stub.chmod(0o755)
        self.baseline = scripts / "style-exceptions.txt"
        self.baseline.write_text(ORIGINAL, encoding="utf-8")
        subprocess.run([GIT, "init", "-q"], cwd=self.root, check=True)

    def run_script(self, mode):
        env = {**os.environ, "LINT_STUB_MODE": mode}
        return subprocess.run(
            [BASH, str(self.root / "scripts" / "update-style-exceptions.sh")],
            cwd=self.root,
            capture_output=True,
            text=True,
            env=env,
            timeout=30,
        )

    def test_interrupt_during_lint_restores_baseline(self):
        for sig in (signal.SIGINT, signal.SIGTERM):
            with self.subTest(sig=sig):
                self.baseline.write_text(ORIGINAL, encoding="utf-8")
                env = {**os.environ, "LINT_STUB_MODE": "sleep"}
                proc = subprocess.Popen(
                    [BASH, str(self.root / "scripts" / "update-style-exceptions.sh")],
                    cwd=self.root,
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    start_new_session=True,
                )
                try:
                    # Wait until the script has truncated the baseline and
                    # is inside the (sleeping) lint pass.
                    deadline = time.monotonic() + 10
                    while self.baseline.read_text(encoding="utf-8") != "":
                        if time.monotonic() > deadline:
                            self.fail("baseline was never truncated")
                        time.sleep(0.05)
                    os.killpg(proc.pid, sig)
                    proc.communicate(timeout=10)
                finally:
                    if proc.poll() is None:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.communicate()
                self.assertEqual(
                    self.baseline.read_text(encoding="utf-8"), ORIGINAL
                )

    def test_successful_regeneration_replaces_baseline(self):
        result = self.run_script("ok")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        text = self.baseline.read_text(encoding="utf-8")
        self.assertIn("ERR_LIN", text)
        self.assertNotIn("ERR_TAC", text)

    def test_lint_failure_restores_baseline(self):
        result = self.run_script("fail")
        self.assertEqual(result.returncode, 124, result.stdout + result.stderr)
        self.assertEqual(self.baseline.read_text(encoding="utf-8"), ORIGINAL)


if __name__ == "__main__":
    unittest.main()
