"""Argument dispatch of the Hachi runtime executable.

A mistyped flag (`--ful`) used to fall through to the fast checks and exit
successfully, as if the composed run had been requested and passed. Only the
documented combinations may run; anything else is a usage error.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
SOURCE = (SCRIPTS / "HachiRuntime.lean").read_text(encoding="utf-8")


class HachiRuntimeArgs(unittest.TestCase):
    def test_dispatch_is_exact_not_contains(self):
        self.assertNotIn("args.contains", SOURCE)
        for arm in ('| [] =>', '| ["--full"] =>', '| ["--timing"] =>',
                    '| ["--full", "--timing"] =>', '| ["--timing", "--full"] =>'):
            self.assertIn(arm, SOURCE)
        self.assertIn("usage: hachi-runtime [--full] [--timing]", SOURCE)

    @unittest.skipUnless(shutil.which("lean"), "lean toolchain not on PATH")
    def test_mistyped_flag_fails_instead_of_running_fast_checks(self):
        main = SOURCE[SOURCE.rindex("\ndef main"):]
        snippet = (
            "namespace HachiRuntime\n"
            'def runFast : IO Unit := IO.println "FAST"\n'
            'def runFull : IO Unit := IO.println "FULL"\n'
            'def runTiming : IO Unit := IO.println "TIMING"\n'
            "end HachiRuntime\n" + main)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Main.lean"
            path.write_text(snippet, encoding="utf-8")

            def run(*args):
                return subprocess.run(
                    ["lean", "--run", str(path), *args],
                    capture_output=True, text=True, timeout=120)

            self.assertEqual(run().stdout, "FAST\n")
            self.assertEqual(run("--full").stdout, "FAST\nFULL\n")
            self.assertEqual(run("--timing").stdout, "TIMING\n")
            for bad in (("--ful",), ("--full", "extra"), ("--full", "--full")):
                result = run(*bad)
                self.assertNotEqual(result.returncode, 0, bad)
                self.assertNotIn("FAST", result.stdout, bad)


if __name__ == "__main__":
    unittest.main()
