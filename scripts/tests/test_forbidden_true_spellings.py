"""forbidden_tokens.py must see every spelling of the builtin `True`.

`«True»` is the same name component as `True`, and `_root_.True` names the
builtin explicitly, so a theorem stated with either spelling is the same
vacuous `: True` placebo as the plain spelling. `_root_.True` also cannot be
rebound by a binder or `variable`, unlike the bare spelling.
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


class ForbiddenTrueSpellings(unittest.TestCase):
    def assert_rejected(self, source: str):
        result = run_precheck(source)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("forbidden vacuous placebo", result.stderr)

    def assert_clean(self, source: str):
        result = run_precheck(source)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_quoted_true_placebo_is_rejected(self):
        self.assert_rejected("theorem foo_residual : «True» := trivial\n")

    def test_root_true_placebo_is_rejected(self):
        self.assert_rejected("theorem foo_residual : _root_.True := trivial\n")
        self.assert_rejected("theorem foo_residual : _root_.«True» := trivial\n")

    def test_mixed_true_spellings_in_connectives_are_rejected(self):
        self.assert_rejected(
            "theorem foo_residual : «True» ∧ _root_.True := ⟨trivial, trivial⟩\n")
        self.assert_rejected(
            "theorem foo_residual : True → «True» := fun _ => trivial\n")

    def test_root_true_is_not_shadowed_by_a_binder(self):
        # The binder rebinds the bare spelling only; `_root_.True` still
        # names the builtin, so this statement proves nothing.
        self.assert_rejected(
            "theorem foo_residual (True : Prop) : _root_.True := trivial\n")

    def test_shadowed_bare_and_quoted_true_stay_clean(self):
        self.assert_clean(
            "theorem t (True : Prop) : «True» → True := fun h => h\n")

    def test_lookalike_names_stay_clean(self):
        self.assert_clean("def Trueish : Prop := False\n"
                          "theorem t : Trueish → Trueish := fun h => h\n")
        self.assert_clean("namespace F\ndef True : Prop := False\n"
                          "theorem t : F.True → F.True := fun h => h\nend F\n")


if __name__ == "__main__":
    unittest.main()
