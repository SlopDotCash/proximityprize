"""Value-taking flags of retiredsweep must not swallow the next flag.

`--out --require-empty` used to write the report to a file literally named
`--require-empty` and exit 0, so the mandatory retirement gate never ran.
The same held for `--baseline` and `--root`. A missing value is an
infrastructure error (exit 2), never a pass.
"""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
REPO = SCRIPTS.parent
# The probe runs from a scratch cwd so that a swallowed flag cannot write into
# the checkout; elan then cannot see the repo's `lean-toolchain`, so pin it.
LEAN_ENV = {**os.environ, "ELAN_TOOLCHAIN":
            (REPO / "lean-toolchain").read_text(encoding="utf-8").strip()}
SOURCE = (SCRIPTS / "RetiredProbabilitySweep.lean").read_text(encoding="utf-8")


class RetiredSweepFlagValues(unittest.TestCase):
    def test_every_value_flag_is_guarded(self):
        self.assertIn("def missingValue", SOURCE)
        for flag in ("--out", "--baseline", "--root"):
            self.assertIn(f"retiredsweep: {flag} requires a", SOURCE)

    @unittest.skipUnless(shutil.which("lean"), "lean toolchain not on PATH")
    def test_flag_as_value_exits_2_and_writes_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            for args in (("--root", "Init", "--out", "--require-empty"),
                         ("--baseline", "--check"),
                         ("--root", "--require-empty"),
                         ("--out", "")):
                result = subprocess.run(
                    ["lean", "--run",
                     str(SCRIPTS / "RetiredProbabilitySweep.lean"), *args],
                    cwd=tmp, env=LEAN_ENV, capture_output=True, text=True, timeout=180)
                self.assertEqual(result.returncode, 2, (args, result.stdout,
                                                        result.stderr))
                self.assertIn("requires a", result.stderr, args)
            self.assertEqual(list(Path(tmp).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
