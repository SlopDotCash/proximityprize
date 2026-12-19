"""CLI argument spelling for the kb lint.

argparse's default prefix matching silently accepted shortened long
options: ``--strict`` meant ``--strict-cited-pages``, ``--use`` meant
``--use-generated-indexes`` (switching the lint's input source), and
``--ref``/``--cit``/``--b`` selected the input paths. Only the
documented spellings should parse.
"""

import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint as kb_lint  # noqa: E402


def parse(argv):
    with mock.patch.object(sys, "argv", ["lint.py", *argv]):
        return kb_lint.parse_args()


class KbLintCliAbbrevTests(unittest.TestCase):
    def test_abbreviated_options_are_rejected(self):
        for argv in (
            ["--strict"],
            ["--use"],
            ["--ref", "references.json"],
            ["--cit", "lean-citations.json"],
            ["--b", "references.bib"],
        ):
            with self.subTest(argv=argv):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        parse(argv)
                self.assertEqual(ctx.exception.code, 2)

    def test_documented_spellings_still_parse(self):
        args = parse(["--strict-cited-pages", "--use-generated-indexes"])
        self.assertTrue(args.strict_cited_pages)
        self.assertTrue(args.use_generated_indexes)


if __name__ == "__main__":
    unittest.main()
