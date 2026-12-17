"""A prime after `!`/`?` and a char literal after a number in lexical_mask.

Lean identifier continuation characters include `!`, `?` and `'` (see
`isIdRest` in scripts/lean_lexer.py), so the `'` in `foo!'` is a prime
suffix, and a numeric literal is a single token, so `1'"'` is the number
`1` then the character `'"'`. The extractor's mask used the preceding
character alone (`isalnum` or `_`/`'`): it matched `' '` in `foo!' '"'`
as a character literal and left the `"` to open a phantom string that
swallowed the following commands (or raised "unclosed string"), and it
treated the `'` in `1'"'` as a prime, with the same phantom string.
The raw-string guard used the same preceding-character test, so
`1r#"..."#` was read as a plain string instead of a raw one.
"""

from pathlib import Path
import sys
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import extract_downstream_extensions as extractor


class CharPrimeMaskTests(unittest.TestCase):
    def test_bang_and_question_primed_names_keep_following_commands(self):
        for name in ("foo!'", "foo?'"):
            with self.subTest(name=name):
                source = f"def a := {name} '\"'\ntheorem real : True := by trivial\n"
                self.assertEqual(extractor.declaration_names(source), {"a", "real"})

    def test_phantom_string_does_not_swallow_later_commands(self):
        source = ("def a := foo!' '\"'\n"
                  "theorem real : True := by trivial\n"
                  "def s := \"x\"\n"
                  "def q := '\"'\n")
        self.assertEqual(extractor.declaration_names(source),
                         {"a", "real", "s", "q"})

    def test_char_literal_after_a_numeric_token(self):
        for number in ("1", "0x1F", "1.5", "1e5"):
            with self.subTest(number=number):
                source = f"def a := {number}'\"'\ntheorem real : True := by trivial\n"
                self.assertEqual(extractor.declaration_names(source), {"a", "real"})

    def test_raw_string_after_a_numeric_token(self):
        source = "def a := 1r#\"x\"y\"#\ntheorem real : True := by trivial\n"
        self.assertEqual(extractor.declaration_names(source), {"a", "real"})

    def test_plain_prime_and_char_controls(self):
        for source in ("def a := foo' '\"'\ntheorem real : True := by trivial\n",
                       "def a := x1' '\"'\ntheorem real : True := by trivial\n",
                       "def q : Char := '\"'\ntheorem real : True := by trivial\n",
                       "def q : Char := '\\''\ntheorem real : True := by trivial\n"):
            with self.subTest(source=source):
                names = extractor.declaration_names(source)
                self.assertIn("real", names)


if __name__ == "__main__":
    unittest.main()
