"""A quoted name part ends at ``»``; the next token starts fresh.

Lean's ``identFnAux`` continues a name after a ``«...»`` component only at
a dot, so in ``«f»'"'`` the quote opens the character literal ``'"'``, in
``«f»1'"'`` the digit starts a numeric token, and in ``«f»r#"..."#`` the
``r`` opens a raw string -- the same boundaries ``scripts/lean_lexer.py``
lexes (its ``COMP`` is a complete component). The audit instead treated
``»`` as a name-continuation character: the ``'`` became a prime suffix,
its ``"`` opened a phantom string that blanked the ``sorry`` after it,
and a raw string after a quoted name was read as a plain string, counting
a ``sorry`` inside the raw literal while missing the real one after it.
"""

import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "source-trust-audit.py"
spec = importlib.util.spec_from_file_location(
    "source_trust_quoted_name_char", SCRIPT)
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)


def admissions(source: str) -> list:
    return [item for item in audit.scan_source("ArkLib/Probe.lean", source)
            if item.kind == "admission"]


class QuotedNameCharTests(unittest.TestCase):
    def test_char_after_quoted_name_does_not_hide_sorry(self):
        source = ("def c : Char := «f»'\"'\n"
                  "theorem t : False := sorry\n"
                  "def s : String := \"x\"\n")
        self.assertEqual(len(admissions(source)), 1)

    def test_number_and_char_after_quoted_name_do_not_hide_sorry(self):
        source = ("def c : Char := «f»1'\"'\n"
                  "theorem t : False := sorry\n"
                  "def s : String := \"x\"\n")
        self.assertEqual(len(admissions(source)), 1)

    def test_raw_string_after_quoted_name_holds_no_admission(self):
        source = ("def s : String := «f»r#\"a \" sorry\"#\n"
                  "theorem ok : True := trivial\n")
        self.assertEqual(admissions(source), [])

    def test_raw_string_after_quoted_name_counts_only_the_real_sorry(self):
        source = ("def s : String := «f»r#\"a \" sorry\"#\n"
                  "theorem t : False := sorry\n")
        found = admissions(source)
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0].line, 2)


class Controls(unittest.TestCase):
    def test_plain_prime_is_still_a_prime(self):
        source = ("def c : Char := f' '\"'\n"
                  "theorem t : False := sorry\n")
        self.assertEqual(len(admissions(source)), 1)

    def test_prime_inside_a_quoted_name_stays_inside_it(self):
        source = "def «f'» : Nat := sorry\n"
        self.assertEqual(len(admissions(source)), 1)

    def test_plain_char_literal(self):
        source = ("def c : Char := '\"'\n"
                  "theorem t : False := sorry\n")
        self.assertEqual(len(admissions(source)), 1)


if __name__ == "__main__":
    unittest.main()
