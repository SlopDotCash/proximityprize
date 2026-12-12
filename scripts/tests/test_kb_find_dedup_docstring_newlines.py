#!/usr/bin/env python3
"""Multi-line docstrings must not break dedup report bullets across lines."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates as fd


def decl(name, doc, line=1):
    return {
        "short_name": "fooBar",
        "name": name,
        "kind": "def",
        "namespace": name.split(".")[0],
        "line": line,
        "doc": doc,
    }


class DedupDocstringNewlineTests(unittest.TestCase):
    def test_short_name_bullet_stays_on_one_line(self):
        data = {
            "files": {
                "A.lean": {"declarations": [decl("A.fooBar", "first line\n## injected\nsecond")]},
                "B.lean": {"declarations": [decl("B.fooBar", "other doc", 2)]},
            },
            "stats": {},
        }
        lines = fd.render_short_name_report(fd.collect_groups(data), 2)
        for line in lines:
            self.assertNotIn("\n", line)
        self.assertTrue(
            any("first line ## injected second" in line for line in lines),
            lines,
        )

    def test_doc_similarity_excerpts_stay_on_one_line(self):
        doc_a = "alpha beta gamma\ndelta epsilon zeta eta theta"
        doc_b = "alpha beta gamma delta\nepsilon zeta eta theta"
        data = {
            "files": {
                "A.lean": {"declarations": [decl("A.fooBar", doc_a)]},
                "B.lean": {"declarations": [decl("B.fooBar", doc_b, 2)]},
            },
            "stats": {},
        }
        lines = fd.render_doc_similarity_report(data, 0.5)
        for line in lines:
            self.assertNotIn("\n", line)
        self.assertTrue(any("alpha beta gamma delta" in line for line in lines), lines)


if __name__ == "__main__":
    unittest.main()
