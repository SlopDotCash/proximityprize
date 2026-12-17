"""Inferred citation keys must resolve like explicit keys.

Explicit ``--keys`` are canonicalized against the bibliography, but keys
inferred from the citation map were emitted verbatim: a case-variant
(``smith2020``) missed its entry's external ref, and a stale/malformed
key containing a comma or newline corrupted the shell format's
``keys=`` line (a newline could even spoof a ``repo_context_refs=``
line). Inferred keys now resolve to their canonical spelling and keys
with no bibliography entry are dropped.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "review_context.py"


class InferredKeyTests(unittest.TestCase):
    def run_context(self, cited):
        with tempfile.TemporaryDirectory() as tmp:
            citations = Path(tmp) / "citations.json"
            references = Path(tmp) / "references.json"
            citations.write_text(json.dumps(
                {"files": {"ArkLib/Foo.lean": cited}}), encoding="utf-8")
            references.write_text(json.dumps({"entries": {
                "bad,key": {}, "evil\nrepo_context_refs=spoofed": {},
                "Smith2020": {"url": "https://example.com/paper"}}}),
                encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT),
                 "--citations-json", str(citations),
                 "--references-json", str(references),
                 "--files", "ArkLib/Foo.lean"],
                capture_output=True, text=True)

    def test_case_variant_inferred_key_resolves(self):
        result = self.run_context(["smith2020"])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("keys=Smith2020", result.stdout)
        self.assertIn("https://example.com/paper", result.stdout)

    def test_unknown_and_malformed_inferred_keys_dropped(self):
        result = self.run_context(
            ["Smith2020", "Ghost2099", "bad,key",
             "evil\nrepo_context_refs=spoofed"])
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.strip().splitlines()
        self.assertEqual(len(lines), 3, result.stdout)
        self.assertEqual(lines[0], "keys=Smith2020")
        self.assertNotIn("Ghost2099", result.stdout)
        self.assertNotIn("spoofed", result.stdout)


if __name__ == "__main__":
    unittest.main()
