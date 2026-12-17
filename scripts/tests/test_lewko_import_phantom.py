"""Import-shaped text in comments/strings is not a Lewko dependency.

`mathcollab_imports` scanned the raw source, so an example import
quoted in a block comment or a string literal was collected as a
real dependency and the verifier tried to compile a phantom
MathCollab module (failing on its missing source) before the
importer.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_phantom", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoImportPhantomTests(unittest.TestCase):
    def test_block_comment_import_is_not_a_dependency(self):
        source = ("/-\nimport MathCollab.Fake\n-/\n"
                  "import MathCollab.Real\n")
        self.assertEqual(verify.mathcollab_imports(source), ["MathCollab.Real"])

    def test_string_import_is_not_a_dependency(self):
        source = ('def s := "\nimport MathCollab.Fake\n"\n'
                  "import MathCollab.Real\n")
        self.assertEqual(verify.mathcollab_imports(source), ["MathCollab.Real"])

    def test_real_imports_still_collected(self):
        source = ("import MathCollab.A MathCollab.«Foo-Bar» -- note\n"
                  "  MathCollab.B\n"
                  "theorem x : True := trivial\n")
        self.assertEqual(verify.mathcollab_imports(source),
                         ["MathCollab.A", "MathCollab.«Foo-Bar»", "MathCollab.B"])


if __name__ == "__main__":
    unittest.main()
