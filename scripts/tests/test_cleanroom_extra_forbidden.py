"""Extra-forbidden manifest tokens must match whole Lean names, not substrings.

`check_signature` rejected a hypothesis mentioning e.g. `CoreInputExtra` or
`Other.CoreInput` when the manifest forbade `CoreInput`, although neither is
the Lean name `CoreInput` -- the conclusion check in the same function already
uses `token_pattern` (whole-name, dot-aware) for exactly this distinction.
"""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import proximity_prize_cleanroom_audit as audit


def output(signature, name="candidate"):
    return f"{name} {signature}\n'{name}' does not depend on any axioms\n"


def target(extra=("CoreInput",)):
    return audit.Entry("active", "Init", "candidate", "mcaPrize", extra, 1)


class ExtraForbiddenWholeNameTests(unittest.TestCase):
    def test_longer_identifier_is_not_the_forbidden_token(self):
        self.assertEqual(
            audit.check_signature(target(), output("(h : CoreInputExtra) : mcaPrize 0")),
            [],
        )

    def test_namespaced_name_is_not_the_bare_forbidden_token(self):
        self.assertEqual(
            audit.check_signature(target(), output("(h : Other.CoreInput) : mcaPrize 0")),
            [],
        )
        self.assertEqual(
            audit.check_signature(target(), output("(h : CoreInput.Sub) : mcaPrize 0")),
            [],
        )

    def test_exact_forbidden_token_in_a_premise_is_still_rejected(self):
        for signature in (
            "(h : CoreInput) : mcaPrize 0",
            ": CoreInput → mcaPrize 0",
            ": ∀ (h : CoreInput), mcaPrize 0",
        ):
            with self.subTest(signature=signature):
                errors = audit.check_signature(target(), output(signature))
                self.assertTrue(
                    any("forbidden manifest token 'CoreInput'" in e for e in errors),
                    errors,
                )

    def test_dotted_forbidden_token_matches_whole_name_only(self):
        dotted = target(("Foo.Bar",))
        self.assertTrue(
            audit.check_signature(dotted, output("(h : Foo.Bar) : mcaPrize 0"))
        )
        self.assertEqual(
            audit.check_signature(dotted, output("(h : Foo.BarBaz) : mcaPrize 0")),
            [],
        )
        self.assertEqual(
            audit.check_signature(dotted, output("(h : Other.Foo.Bar) : mcaPrize 0")),
            [],
        )

    def test_cli_accepts_longer_identifier_with_forbidden_prefix(self):
        printed = ("candidate (h : CoreInputExtra) : mcaPrize 0\n"
                   "'candidate' does not depend on any axioms\n")
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "targets.txt"
            manifest.write_text(
                "active Init candidate mcaPrize CoreInput\n", encoding="utf-8"
            )
            with patch.object(sys, "argv", ["audit", "--manifest", str(manifest)]), \
                    patch.object(audit, "run_lean", return_value=(0, printed)), \
                    patch.object(audit, "missing_local_modules", return_value=[]), \
                    contextlib.redirect_stdout(io.StringIO()), \
                    contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(audit.main(), 0)


if __name__ == "__main__":
    unittest.main()
