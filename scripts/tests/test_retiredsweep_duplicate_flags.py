"""Duplicate value flags of retiredsweep must not silently replace the first.

`--out first.json --out second.json` used to write only `second.json` and
exit 0, so a caller reading `first.json` saw a stale (or missing) report
from a run that claimed success; `--baseline a --baseline b` likewise gated
on `b` alone, with the first baseline never read. `--root` stays repeatable
by design (`[--root MOD]*`); the single-value flags are now refused when
given twice, as an infrastructure error (exit 2), never a pass.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
SOURCE = (SCRIPTS / "RetiredProbabilitySweep.lean").read_text(encoding="utf-8")


class RetiredSweepDuplicateFlags(unittest.TestCase):
    def test_both_value_flags_refuse_duplicates(self):
        self.assertIn("retiredsweep: duplicate --out argument", SOURCE)
        self.assertIn("retiredsweep: duplicate --baseline argument", SOURCE)

    @unittest.skipUnless(shutil.which("lean"), "lean toolchain not on PATH")
    def test_duplicate_exits_2_and_writes_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            for args in (("--root", "Init.Prelude",
                          "--out", "first.json", "--out", "second.json"),
                         ("--root", "Init.Prelude", "--check",
                          "--baseline", "first.json",
                          "--baseline", "second.json")):
                result = subprocess.run(
                    ["lean", "--run",
                     str(SCRIPTS / "RetiredProbabilitySweep.lean"), *args],
                    cwd=tmp, capture_output=True, text=True, timeout=180)
                self.assertEqual(result.returncode, 2, (args, result.stdout,
                                                        result.stderr))
                self.assertIn("duplicate --", result.stderr, args)
            self.assertEqual(list(Path(tmp).iterdir()), [])
            # A single --out still works, and --root stays repeatable.
            ok = subprocess.run(
                ["lean", "--run",
                 str(SCRIPTS / "RetiredProbabilitySweep.lean"),
                 "--root", "Init.Prelude", "--root", "Init.Prelude",
                 "--out", "report.json"],
                cwd=tmp, capture_output=True, text=True, timeout=180)
            self.assertEqual(ok.returncode, 0, (ok.stdout, ok.stderr))
            self.assertTrue((Path(tmp) / "report.json").exists())


if __name__ == "__main__":
    unittest.main()
