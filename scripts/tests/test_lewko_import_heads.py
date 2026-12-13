#!/usr/bin/env python3
"""The Lewko import list must stop at coinductive/seal-style heads.

`_NEXT_COMMAND` in integration/lewko/verify.py lagged the canonical
list in check-research-boundary.py by 24 heads, including
`coinductive`, `add_decl_doc`, `seal` and `unseal`. Those command
lines are all name-shaped tokens, so `mathcollab_imports` swallowed
them as import continuations: `coinductive MathCollab.Foo where`
after an import reported MathCollab.Foo as a dependency, and
`compile_module` then tried to read a MathCollab/Foo.lean that does
not exist.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_heads", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoImportHeadTests(unittest.TestCase):
    def test_import_list_stops_at_all_name_command_heads(self):
        for command in (
            "coinductive MathCollab.Foo where",
            'add_decl_doc MathCollab.Foo "docs"',
            "seal MathCollab.Foo",
            "unseal MathCollab.Foo",
        ):
            with self.subTest(command=command):
                self.assertEqual(
                    verify.mathcollab_imports(
                        "import MathCollab.A\n" + command + "\n"),
                    ["MathCollab.A"],
                )

    def test_real_continuation_still_followed(self):
        self.assertEqual(
            verify.mathcollab_imports(
                "import MathCollab.A\n"
                "  MathCollab.B\n"
                "coinductive MathCollab.Foo where\n"
            ),
            ["MathCollab.A", "MathCollab.B"],
        )


if __name__ == "__main__":
    unittest.main()
