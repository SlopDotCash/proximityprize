"""The banned-import list must stop at coinductive/seal-style heads.

`_NEXT_COMMAND` in lint-style.py lagged the copies in
check-research-boundary.py and integration/check_consolidation.py:
`coinductive`, `add_decl_doc`, `seal` and `unseal` were missing. Those
command lines are all module-shaped tokens, so the import-continuation
walk swallowed them and reported a banned import that does not exist
(`coinductive Mathlib.Tactic where` after an import read as importing
Mathlib.Tactic, `seal Lake.Foo` as importing Lake).
"""

import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


def load_linter():
    spec = importlib.util.spec_from_file_location(
        "lint_style", SCRIPTS / "lint-style.py")
    module = importlib.util.module_from_spec(spec)
    argv = sys.argv
    sys.argv = ["lint-style.py"]
    try:
        spec.loader.exec_module(module)
    finally:
        sys.argv = argv
    return module


class BannedImportHeadTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.linter = load_linter()

    def banned(self, source):
        lines = list(enumerate(source.splitlines(True), 1))
        errors, _ = self.linter.banned_import_check(
            lines, Path("Example.lean"))
        return [(code, line_nr) for code, line_nr, _ in errors]

    def test_import_list_stops_at_all_name_command_heads(self):
        for command in (
            "coinductive Mathlib.Tactic where",
            'add_decl_doc Mathlib.Tactic "docs"',
            "seal Lake.Foo",
            "unseal Lake.Foo",
        ):
            with self.subTest(command=command):
                self.assertEqual(
                    self.banned("import Foo\n" + command + "\n"), [])

    def test_real_continuation_still_rejected(self):
        self.assertEqual(
            self.banned("import Foo\n  Mathlib.Tactic\n"),
            [(self.linter.ERR_TAC, 2)],
        )
        self.assertEqual(
            self.banned("import Mathlib.Tactic\nseal Lake.Foo\n"),
            [(self.linter.ERR_TAC, 1)],
        )


if __name__ == "__main__":
    unittest.main()
