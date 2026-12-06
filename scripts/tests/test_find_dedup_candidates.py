"""`find_dedup_candidates.py --out` outside the repo must not crash.

The script's own usage text documents `--out /tmp/dedup.md`, but `main()`
printed the output path via `out.relative_to(REPO_ROOT)`, which raises
`ValueError` for any path outside the repository — so the documented
invocation exited 1 even though the report had already been written.
"""

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from find_dedup_candidates import main


MINIMAL_CATALOG = {
    "files": {
        "ArkLib/A.lean": {
            "declarations": [
                {
                    "short_name": "foo",
                    "name": "N.foo",
                    "kind": "def",
                    "namespace": "N",
                    "line": 1,
                    "signature": "def foo",
                    "doc": "Does foo things in this module.",
                }
            ]
        },
        "ArkLib/B.lean": {
            "declarations": [
                {
                    "short_name": "foo",
                    "name": "M.foo",
                    "kind": "def",
                    "namespace": "M",
                    "line": 1,
                    "signature": "def foo",
                    "doc": "Does foo things in that module.",
                }
            ]
        },
    },
    "stats": {
        "ArkLib": {"files": 2, "declarations": 2},
    },
}


class DedupReportOutsideRepoTests(unittest.TestCase):
    def test_outside_repo_output_path_exits_zero(self):
        with tempfile.TemporaryDirectory() as tmp:
            inp = Path(tmp) / "decls.json"
            out = Path(tmp) / "dedup.md"
            inp.write_text(json.dumps(MINIMAL_CATALOG), encoding="utf-8")
            argv = [
                "find_dedup_candidates.py",
                "--in", str(inp),
                "--out", str(out),
            ]
            with mock.patch.object(sys, "argv", argv):
                self.assertEqual(main(), 0)
            self.assertTrue(out.exists())
            self.assertIn("dedup-candidate report", out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
