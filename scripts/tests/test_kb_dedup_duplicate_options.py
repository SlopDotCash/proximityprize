"""Duplicate scalar options for the dedup-candidate report.

Plain argparse ``store`` is last-wins, so ``--out a.md --out b.md``
silently wrote the report to ``b.md`` and dropped ``a.md``, and a
repeated ``--in``/``--min-group``/``--doc-threshold`` likewise re-aimed
the report. A second spelling of any scalar option should be refused.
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


class DedupDuplicateOptionTests(unittest.TestCase):
    def test_duplicate_scalar_options_are_rejected(self):
        for argv in (
            ["--in", "a.json", "--in", "b.json"],
            ["--out", "a.md", "--out=b.md"],
            ["--min-group", "2", "--min-group", "3"],
            ["--doc-threshold", "0.8", "--doc-threshold", "0.9"],
        ):
            with self.subTest(argv=argv):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        parse(argv)
                self.assertEqual(ctx.exception.code, 2)

    def test_single_spellings_still_parse(self):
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
