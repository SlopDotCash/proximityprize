"""Argument dispatch of the sumcheck, toy-problem and FRI runtimes.

Their `main` took no arguments, so a mistyped or invented flag ran
the default checks and exited successfully, as if the requested mode
had run. `hachi-runtime` already refuses unknown arguments for this
reason; these three now match it.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
RUNTIMES = {
    "SumcheckRuntime.lean": (
        "sumcheck-runtime",
        "SumcheckRuntime",
        ("runChecks", "quadraticChecks"),
        "SUMCHECK",
    ),
    "ToyProblemRuntime.lean": (
        "toyproblem-runtime",
        "ToyProblemRuntime",
        ("run",),
        "TOY",
    ),
    "FriExtractorRuntime.lean": (
        "fri-extractor-runtime",
        "FriExtractorRuntime",
        ("arithmeticChecks", "extractorChecks"),
        "FRI",
    ),
}


class RuntimeExeArgs(unittest.TestCase):
    def test_dispatch_is_exact(self):
        for filename, (exe, _namespace, _stubs, _marker) in RUNTIMES.items():
            source = (SCRIPTS / filename).read_text(encoding="utf-8")
            with self.subTest(exe=exe):
                self.assertIn("def main (args : List String)", source)
                self.assertIn("| [] =>", source)
                self.assertIn(f"usage: {exe}", source)

    @unittest.skipUnless(shutil.which("lean"), "lean toolchain not on PATH")
    def test_unknown_argument_fails_instead_of_running_checks(self):
        for filename, (exe, namespace, stubs, marker) in RUNTIMES.items():
            source = (SCRIPTS / filename).read_text(encoding="utf-8")
            main = source[source.rindex("\ndef main"):]
            defs = "".join(
                f'def {name} : IO Unit := IO.println "{marker}"\n'
                for name in stubs
            )
            snippet = f"namespace {namespace}\n{defs}end {namespace}\n" + main
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "Main.lean"
                path.write_text(snippet, encoding="utf-8")

                def run(*args):
                    return subprocess.run(
                        ["lean", "--run", str(path), *args],
                        capture_output=True, text=True, timeout=120)

                with self.subTest(exe=exe):
                    self.assertIn(marker, run().stdout)
                    for bad in (("--full",), ("extra",), ("--full", "--full")):
                        result = run(*bad)
                        self.assertNotEqual(result.returncode, 0, bad)
                        self.assertNotIn(marker, result.stdout, bad)


if __name__ == "__main__":
    unittest.main()
