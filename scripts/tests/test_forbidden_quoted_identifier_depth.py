"""A guillemet-quoted identifier is one name atom in every depth scan.

Lean names may be quoted (`«(»`, `«x:y»`), and the brackets or colon
inside the quotes are part of the name. The signature scans counted
them as syntax: a binder named `«(»` raised the bracket depth for the
rest of the header, hiding the statement colon and the `:=`, so
`theorem foo («(» : Nat) : True := trivial` passed the vacuous-`True`
precheck clean. The binder-name scan merged such a group with its
type, so a type merely mentioning `True` read as binding it, and the
`:` in `«x:y»` truncated a binder head, losing a `True` bound later in
the same group and flagging a real statement about that variable.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import forbidden_tokens

SCRIPT = Path(__file__).resolve().parents[1] / "forbidden_tokens.py"


def run_precheck(source: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Probe.lean"
        path.write_text(source, encoding="utf-8")
        env = {**os.environ, "PYTHONIOENCODING": "utf-8"}
        return subprocess.run([sys.executable, str(SCRIPT), str(path)],
                              capture_output=True, text=True, encoding="utf-8",
                              env=env)


class ForbiddenQuotedIdentifierDepth(unittest.TestCase):
    def assert_rejected(self, source: str):
        result = run_precheck(source)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)

    def assert_clean(self, source: str):
        result = run_precheck(source)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_quoted_bracket_binder_does_not_hide_a_placebo(self):
        self.assert_rejected(
            "theorem foo_residual («(» : Nat) : True := trivial\n")
        self.assert_rejected(
            "def foo_residual («(» : Nat) : True := trivial\n")
        # The binder's type mentions `True` but does not bind it.
        self.assert_rejected(
            "theorem foo_residual («(» : True → Nat) : True := trivial\n")

    def test_quoted_colon_group_still_binds_true(self):
        # `True` here is the binder variable, proved from `h`.
        self.assert_clean(
            "theorem foo («x:y» True : Prop) (h : True) : True := h\n")

    def test_plain_and_quoted_controls(self):
        self.assert_rejected(
            "theorem foo_residual (x : Nat) : True := trivial\n")
        self.assert_rejected(
            "theorem foo_residual («xy» : Nat) : True := trivial\n")
        self.assert_clean(
            "theorem foo (True : Prop) (h : True) : True := h\n")

    def test_depth_helpers_skip_quoted_identifiers(self):
        self.assertEqual(
            forbidden_tokens.top_level_result_type(" («(» : Nat) : True"),
            "True")
        self.assertEqual(
            forbidden_tokens.top_level_result_type(" : True ∨ «x:y»"),
            "True ∨ «x:y»")
        self.assertEqual(
            forbidden_tokens.binder_names("(«(» : True → Nat)"), {"«(»"})
        self.assertEqual(
            forbidden_tokens.binder_names("(«x:y» True : Prop)"),
            {"«x:y»", "True"})
        self.assertEqual(
            forbidden_tokens.binder_names("(x : True → Nat)"), {"x"})
        self.assertEqual(forbidden_tokens.strip_outer_parens("((«(»))"), "«(»")
        self.assertEqual(forbidden_tokens.strip_outer_parens("((True))"), "True")


if __name__ == "__main__":
    unittest.main()
