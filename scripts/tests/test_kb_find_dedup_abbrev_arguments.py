"""find_dedup_candidates must refuse abbreviated option spellings."""

import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates  # noqa: E402


def parse(argv):
    with mock.patch.object(sys, "argv", ["find_dedup_candidates.py", *argv]):
        return find_dedup_candidates.parse_args()


class FindDedupAbbrevArguments(unittest.TestCase):
    def test_abbreviated_options_refused(self):
        for argv in (["--o", "x.md"], ["--min", "2"], ["--doc", "0.5"],
                     ["--i", "x.json"]):
            with self.subTest(argv=argv):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        parse(argv)
                self.assertEqual(ctx.exception.code, 2)

    def test_exact_options_still_parse(self):
        args = parse(["--out", "x.md", "--min-group", "3",
                      "--doc-threshold", "0.5"])
        self.assertEqual(args.min_group, 3)
        self.assertEqual(args.doc_threshold, 0.5)


if __name__ == "__main__":
    unittest.main()
