"""CLI argument spelling for the dedup-candidate report.

argparse's default prefix matching silently accepted shortened long
options: ``--o`` meant ``--out`` (the report path that gets overwritten),
``--i`` meant ``--in``, and ``--m``/``--d`` meant ``--min-group`` /
``--doc-threshold``. Only the documented spellings should parse.
"""

import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates  # noqa: E402


def parse(argv):
    with mock.patch.object(sys, "argv", ["find_dedup_candidates.py", *argv]):
        return find_dedup_candidates.parse_args()


class DedupCliAbbrevTests(unittest.TestCase):
    def test_abbreviated_options_are_rejected(self):
        for argv in (
            ["--o", "report.md"],
            ["--i", "decls.json"],
            ["--m", "3"],
            ["--d", "0.9"],
            ["--min", "3"],
            ["--doc", "0.9"],
        ):
            with self.subTest(argv=argv):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        parse(argv)
                self.assertEqual(ctx.exception.code, 2)

    def test_documented_spellings_still_parse(self):
        args = parse([
            "--in", "decls.json",
            "--out", "report.md",
            "--min-group", "3",
            "--doc-threshold", "0.9",
        ])
        self.assertEqual(args.inp, Path("decls.json"))
        self.assertEqual(args.out, Path("report.md"))
        self.assertEqual(args.min_group, 3)
        self.assertEqual(args.doc_threshold, 0.9)


if __name__ == "__main__":
    unittest.main()
