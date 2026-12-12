#!/usr/bin/env python3
"""Bracketed keys inside string literals are data, not citations.

The citation extractor scanned raw file text, so `def s := "[Smith2020]"`
recorded a citation edge to Smith2020 — scaffolding a paper page and
failing strict-cited-pages lint for a key no comment cites. Citations in
comments/docstrings (the actual convention) must keep counting, as must
bracketed keys in code. The shared Lean lexer already classifies literal
characters; mask those and scan the rest.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations


class CitationStringLiteralTests(unittest.TestCase):
    def test_string_literal_key_is_not_a_citation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            root.mkdir()
            (root / "Foo.lean").write_text(
                'def s := "[Smith2020]"\n'
                'def r := r#"[Jones2021]"#\n'
                "-- [Lee2022] the actual citation\n"
                "/-- Docstring citing [Kim2023]. -/\n"
                "def t := 1\n",
                encoding="utf-8",
            )
            payload = extract_lean_citations.extract_citations(
                [root], ["Smith2020", "Jones2021", "Lee2022", "Kim2023"])
            self.assertEqual(payload["files"],
                             {"ArkLib/Foo.lean": ["Kim2023", "Lee2022"]})


if __name__ == "__main__":
    unittest.main()
