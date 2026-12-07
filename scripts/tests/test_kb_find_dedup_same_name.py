"""Near-duplicate docstrings are reported even for the same declaration name."""

import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates


def decl(name, line):
    return {
        "name": name,
        "short_name": name.rsplit(".", 1)[-1],
        "kind": "theorem",
        "namespace": "Foo",
        "line": line,
        "doc": "alpha bravo charlie delta echo foxtrot golf hotel",
    }


class SameNameDocSimilarityTests(unittest.TestCase):
    def test_same_name_in_different_files_is_reported(self):
        data = {
            "files": {
                "ArkLib/A.lean": {"declarations": [decl("Foo.bar", 3)]},
                "ArkLib/B.lean": {"declarations": [decl("Foo.bar", 7)]},
            },
            "stats": {},
        }
        report = find_dedup_candidates.render_doc_similarity_report(data, 0.85)
        self.assertIn("1 cross-file pairs", report[0])
        self.assertIn("ArkLib/A.lean:3", "\n".join(report))
        self.assertIn("ArkLib/B.lean:7", "\n".join(report))


if __name__ == "__main__":
    unittest.main()
