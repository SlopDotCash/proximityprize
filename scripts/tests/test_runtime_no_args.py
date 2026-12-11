"""The no-argument runtime executables must refuse arguments, not ignore them.

`toyproblem-runtime`, `sumcheck-runtime`, and `fri-extractor-runtime` take no
flags (unlike `hachi-runtime --full`/`--timing`). Their `main` used to take no
argument list at all, so the Lean runtime silently discarded whatever was
passed: a mistyped or copied flag (say `--full`, expecting a heavier run)
ran the plain checks and exited successfully, indistinguishable from the
requested run passing. Any argument is now a usage error and no check runs.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]

# executable name -> (source file, stub for the check entry points `main` calls)
RUNTIMES = {
    "toyproblem-runtime": (
        "ToyProblemRuntime.lean",
        "namespace ToyProblemRuntime\n"
        "def run : IO Unit := IO.println \"RUN\"\n"
        "end ToyProblemRuntime\n",
    ),
    "sumcheck-runtime": (
        "SumcheckRuntime.lean",
        "namespace SumcheckRuntime\n"
        "def runChecks : IO Unit := IO.println \"RUN\"\n"
        "def quadraticChecks : IO Unit := IO.println \"RUN2\"\n"
        "end SumcheckRuntime\n",
    ),
    "fri-extractor-runtime": (
        "FriExtractorRuntime.lean",
        "namespace FriExtractorRuntime\n"
        "def arithmeticChecks : IO Unit := IO.println \"RUN\"\n"
        "def extractorChecks : IO Unit := IO.println \"RUN2\"\n"
        "end FriExtractorRuntime\n",
    ),
}


def extracted_main(source_name):
    text = (SCRIPTS / source_name).read_text(encoding="utf-8")
    return text[text.rindex("\ndef main") + 1:]


class RuntimeNoArgs(unittest.TestCase):
    def test_every_main_takes_args_and_refuses_them(self):
        for exe, (source_name, _stub) in RUNTIMES.items():
            main = extracted_main(source_name)
            self.assertIn("def main (args : List String)", main, exe)
            self.assertIn(f"usage: lake exe {exe} (takes no arguments)",
                          main, exe)

    @unittest.skipUnless(shutil.which("lean"), "lean toolchain not on PATH")
    def test_argument_fails_without_running_checks(self):
        with tempfile.TemporaryDirectory() as tmp:
            for exe, (source_name, stub) in RUNTIMES.items():
                snippet = Path(tmp) / source_name
                snippet.write_text(stub + extracted_main(source_name),
                                   encoding="utf-8")
                ok = subprocess.run(["lean", "--run", str(snippet)],
                                    capture_output=True, text=True,
                                    timeout=180)
                self.assertEqual(ok.returncode, 0, (exe, ok.stdout,
                                                    ok.stderr))
                self.assertIn("RUN", ok.stdout, exe)
                for args in (("--full",), ("--help",), ("extra", "args")):
                    bad = subprocess.run(
                        ["lean", "--run", str(snippet), *args],
                        capture_output=True, text=True, timeout=180)
                    self.assertNotEqual(bad.returncode, 0, (exe, args,
                                                            bad.stdout))
                    self.assertNotIn("RUN", bad.stdout, (exe, args))
                    self.assertIn("takes no arguments", bad.stderr,
                                  (exe, args))


if __name__ == "__main__":
    unittest.main()
