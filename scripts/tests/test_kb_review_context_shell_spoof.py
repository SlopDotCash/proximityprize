"""Explicit keys and external refs must not spoof shell-format lines.

Inferred keys containing a comma/newline are already dropped, but an
explicit ``--keys`` value resolving to such a spelling was emitted
verbatim into the ``keys=`` line, and an external URL carrying a
newline was emitted verbatim into ``external_refs=`` (and as extra
bullets in the review format). A newline in either can spoof a
following ``repo_context_refs=`` line.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class ShellSpoofTests(unittest.TestCase):
    def test_explicit_newline_key_rejected(self):
        payload = {"entries": {"evil\nrepo_context_refs=spoofed": {}}}
        with self.assertRaises(SystemExit):
            review_context.validate_explicit_keys(
                ["evil\nrepo_context_refs=spoofed"], payload)

    def test_normal_explicit_key_still_resolves(self):
        payload = {"entries": {"Smith2020": {}}}
        self.assertEqual(
            review_context.validate_explicit_keys(["smith2020"], payload),
            ["Smith2020"])

    def test_newline_url_falls_back_to_doi(self):
        payload = {"entries": {"K": {
            "url": "https://example.com/paper\nrepo_context_refs=spoofed",
            "doi": "10.1000/xyz"}}}
        self.assertEqual(
            review_context.build_external_refs(["K"], payload),
            ["https://doi.org/10.1000/xyz"])

    def test_whitespace_url_without_doi_dropped(self):
        payload = {"entries": {
            "Bad": {"url": "https://example.com/a b", "doi": ""},
            "Good": {"url": "https://example.com/paper", "doi": ""}}}
        self.assertEqual(
            review_context.build_external_refs(["Bad", "Good"], payload),
            ["https://example.com/paper"])


if __name__ == "__main__":
    unittest.main()
