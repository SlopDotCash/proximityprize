"""Whitespace-bearing citation keys must not reach the shell format.

Inferred keys containing a comma or CR/LF were already dropped, but a
space or tab in a key survived both the inferred and explicit paths
and was emitted verbatim on the ``keys=`` line, where it ends the
assignment and starts a new shell word (``keys=a b``). Explicit keys
resolving to such a spelling are now refused and inferred ones are
dropped, matching the comma/newline handling.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class WhitespaceKeyTests(unittest.TestCase):
    def test_explicit_space_and_tab_keys_rejected(self):
        payload = {"entries": {"a b": {}, "a\tb": {}}}
        for key in ("a b", "a\tb"):
            with self.assertRaises(SystemExit):
                review_context.validate_explicit_keys([key], payload)

    def test_normal_explicit_key_still_resolves(self):
        payload = {"entries": {"Smith2020": {}}}
        self.assertEqual(
            review_context.validate_explicit_keys(["smith2020"], payload),
            ["Smith2020"])

    def test_inferred_whitespace_keys_dropped(self):
        payload = {"entries": {
            "a b": {}, "a\tb": {}, "Smith2020": {}}}
        self.assertEqual(
            review_context.canonicalize_inferred_keys(
                {"a b", "a\tb", "smith2020"}, payload),
            {"Smith2020"})


if __name__ == "__main__":
    unittest.main()
