"""`coinductive` is a declaration kind the forbidden-token gate must know.

The KB catalog and this module's own `_COMMAND_KEYWORDS` already list
`coinductive` beside `inductive`, but `UNSAFE_DECL_RE` and
`_TRUE_DECL_SCOPED_RE` did not. An `unsafe coinductive` therefore
passed the unsafe-declaration policy gate that rejects
`unsafe inductive`, and a namespace-local `coinductive True` was not
recorded as shadowing the builtin, so a following `True -> True`
statement about the local type was reported as a vacuous placebo.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "forbidden_tokens.py"


def run_precheck(source: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Probe.lean"
        path.write_text(source, encoding="utf-8")
        env = {**os.environ, "PYTHONIOENCODING": "utf-8"}
        return subprocess.run([sys.executable, str(SCRIPT), str(path)],
                              capture_output=True, text=True, encoding="utf-8",
                              env=env)


class CoinductiveTests(unittest.TestCase):
    def test_unsafe_coinductive_is_rejected(self):
        result = run_precheck("unsafe coinductive Foo : Prop where\n")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("unsafe", result.stderr)

    def test_coinductive_true_shadows_builtin(self):
        result = run_precheck(
            "namespace F\n"
            "coinductive True : Prop where\n"
            "theorem t : True → True := fun h => h\n"
            "end F\n"
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_plain_true_placebo_still_rejected(self):
        result = run_precheck("theorem t : True → True := fun h => h\n")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("forbidden vacuous placebo", result.stderr)


if __name__ == "__main__":
    unittest.main()
