"""CLI argument spelling for the kb review-context resolver.

argparse's default prefix matching silently accepted shortened long
options: ``--fo`` meant ``--format`` (changing the output shape),
``--k``/``--fi`` meant ``--keys``/``--files``, and ``--cit``/``--ref``
selected the generated-index paths. Only the documented spellings
should parse.
"""

import contextlib
import io
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context  # noqa: E402


def parse(argv):
    with mock.patch.object(sys, "argv", ["review_context.py", *argv]):
        return review_context.parse_args()


class ReviewContextCliAbbrevTests(unittest.TestCase):
    def test_abbreviated_options_are_rejected(self):
        for argv in (
            ["--k", "somekey"],
            ["--fi", "ArkLib/Foo.lean"],
            ["--fo", "review"],
            ["--cit", "lean-citations.json"],
            ["--ref", "references.json"],
        ):
            with self.subTest(argv=argv):
                with contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit) as ctx:
                        parse(argv)
                self.assertEqual(ctx.exception.code, 2)

    def test_documented_spellings_still_parse(self):
        args = parse(["--keys", "somekey", "--format", "review"])
        self.assertEqual(args.keys, ["somekey"])
        self.assertEqual(args.format, "review")


if __name__ == "__main__":
    unittest.main()
