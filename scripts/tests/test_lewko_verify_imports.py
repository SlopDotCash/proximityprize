"""The Lewko verifier must compile every MathCollab dependency a module imports.

Lean's import grammar is ``public? meta? "import" all? ident`` (the same
grammar scripts/check-research-boundary.py documents). Matching only a bare
or ``public`` import silently drops ``meta import`` / ``import all``
dependencies from the compile order, so the verifier then fails on a
missing olean for a module the upstream source legitimately imports.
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


class LewkoImportFormsTests(unittest.TestCase):
    def test_every_import_form_is_followed(self):
        source = (
            "module\n"
            "import MathCollab.Base\n"
            "public import MathCollab.Public\n"
            "meta import MathCollab.Meta\n"
            "public meta import MathCollab.PublicMeta\n"
            "import all MathCollab.All\n"
            "public import all MathCollab.PublicAll\n"
            "import Mathlib.Tactic\n"
            "-- import MathCollab.Commented\n"
        )
        self.assertEqual(
            verify.mathcollab_imports(source),
            [
                "MathCollab.Base",
                "MathCollab.Public",
                "MathCollab.Meta",
                "MathCollab.PublicMeta",
                "MathCollab.All",
                "MathCollab.PublicAll",
            ],
        )

    def test_module_name_on_following_line_is_followed(self):
        # Lean's import symbol consumes the newline, so the module name may
        # sit on the following line (scripts/check-research-boundary.py
        # handles the same continuation, including `all` on its own line).
        source = (
            "module\n"
            "import\n"
            "MathCollab.BareNextLine\n"
            "public import\n"
            "MathCollab.PublicNextLine\n"
            "import all\n"
            "MathCollab.AllNextLine\n"
            "import\n"
            "all\n"
            "MathCollab.AllOwnLine\n"
            # A blank line ends the continuation, as in the boundary script:
            # the bare name after it is not an import.
            "import\n"
            "\n"
            "MathCollab.AfterBlank\n"
            "import\n"
            "theorem MathCollab.NotImport\n"
        )
        self.assertEqual(
            verify.mathcollab_imports(source),
            [
                "MathCollab.BareNextLine",
                "MathCollab.PublicNextLine",
                "MathCollab.AllNextLine",
                "MathCollab.AllOwnLine",
            ],
        )


if __name__ == "__main__":
    unittest.main()
