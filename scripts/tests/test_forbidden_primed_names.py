"""Primed/banged lookalikes are different Lean names, not forbidden tokens.

`TOKEN_RE` / `META_DECL_RE` bounded their tokens with `\\b`, but Lean
identifier characters include `'`/`!`/`?` (isIdRest): `native_decide'`,
`unsafeCast!`, `run_cmd'` and `addDecl'` are ordinary declaration names,
yet the precheck rejected a file defining them as if it used the real
`native_decide` / `unsafeCast` / `run_cmd` / `addDecl`. The trailing
boundary is now Lean's own ID_END (as `sorry_census` already uses for
`sorry'`), while qualified uses (`Lean.ofReduceBool`) still fail.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


def precheck(source: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "ArkLib").mkdir()
        (root / "ArkLib" / "Probe.lean").write_text(source, encoding="utf-8")
        (root / "residual_axioms.txt").write_text("", encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(SCRIPTS / "forbidden_tokens.py"), "--root", str(root),
             "--allowlist", str(root / "residual_axioms.txt"), str(root / "ArkLib")],
            capture_output=True, text=True, encoding="utf-8",
            env={**os.environ, "PYTHONIOENCODING": "utf-8"})


class PrimedNames(unittest.TestCase):
    def test_primed_and_banged_lookalikes_pass(self):
        result = precheck(
            "def native_decide' : Nat := 1\n"
            "def unsafeCast! : Nat := 2\n"
            "def run_cmd' : Nat := 3\n"
            "def addDecl' : Nat := 4\n"
            "def axiomDecl? : Nat := 5\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_real_tokens_still_fail(self):
        for source in ("theorem t : True := by native_decide\n",
                       "def x := unsafeCast 1\n",
                       "run_cmd pure ()\n",
                       "def x := Lean.ofReduceBool true\n"):
            with self.subTest(source=source.strip()):
                result = precheck(source)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
