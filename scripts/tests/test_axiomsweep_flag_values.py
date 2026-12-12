"""Value-taking flags of axiomsweep must not swallow the next flag.

`--out --check` used to write the report to a file literally named `--check`
and exit 0, so the axiom gate never ran. The same held for `--baseline` and
`--root`. A missing value is an infrastructure error (exit 2), never a pass.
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
SOURCE = (SCRIPTS / "AxiomSweep.lean").read_text(encoding="utf-8")


class AxiomSweepFlagValues(unittest.TestCase):
    def test_every_value_flag_is_guarded(self):
        self.assertIn("def missingValue", SOURCE)
        for flag in ("--out", "--baseline", "--root"):
            self.assertIn(f"axiomsweep: {flag} requires a", SOURCE)

    @unittest.skipUnless(shutil.which("lean"), "lean toolchain not on PATH")
    def test_flag_as_value_exits_2_and_writes_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            for args in (("--root", "Init", "--out", "--check"),
                         ("--baseline", "--check"),
                         ("--root", "--check"),
                         ("--out", "")):
                result = subprocess.run(
                    ["lean", "--run", str(SCRIPTS / "AxiomSweep.lean"), *args],
                    cwd=tmp, env=LEAN_ENV, capture_output=True, text=True, timeout=180)
                self.assertEqual(result.returncode, 2, (args, result.stdout,
                                                        result.stderr))
                self.assertIn("requires a", result.stderr, args)
            self.assertEqual(list(Path(tmp).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
