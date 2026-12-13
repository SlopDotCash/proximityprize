"""The Lewko verifier's import walk must stop at the next command.

A command head whose line is all names -- `coinductive MathCollab.Client
where`, `add_decl_doc MathCollab.Foo "..."`, `alias MathCollab.Bar := ...`
-- was not in the walk's next-command vocabulary, so the module it names
was collected as an import and the verifier tried to compile a phantom
MathCollab dependency that no source file imports.
"""

import importlib.util
from pathlib import Path
import sys
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoImportNextCommandTests(unittest.TestCase):
    def test_all_name_command_heads_end_the_import_list(self):
        for head in (
            "coinductive MathCollab.Client where",
            'add_decl_doc MathCollab.Foo "documentation"',
            "alias MathCollab.Bar := MathCollab.Base.value",
            "seal MathCollab.Foo",
        ):
            with self.subTest(head=head):
                source = "import MathCollab.Base\n" + head + "\n"
                self.assertEqual(
                    verify.mathcollab_imports(source), ["MathCollab.Base"]
                )

    def test_continuation_modules_still_followed(self):
        source = (
            "import MathCollab.Base\n"
            "  MathCollab.Continuation\n"
            "theorem endpoint : True := trivial\n"
        )
        self.assertEqual(
            verify.mathcollab_imports(source),
            ["MathCollab.Base", "MathCollab.Continuation"],
        )


if __name__ == "__main__":
    unittest.main()
