"""Comments inside a Lewko import list must not drop later modules.

The verifier compiles MathCollab dependencies in import order. A comment
between listed modules (`import MathCollab.A -- note` then an indented
`MathCollab.B`, or a `/- note -/` line) ended its scan of the list, so
the later modules were never compiled before their importer.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_comments", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


class LewkoImportCommentTests(unittest.TestCase):
    def test_line_comment_does_not_end_the_list(self):
        source = ("import MathCollab.A -- the affine endpoint\n"
                  "  MathCollab.B\n"
                  "theorem x : True := trivial\n")
        self.assertEqual(verify.mathcollab_imports(source),
                         ["MathCollab.A", "MathCollab.B"])

    def test_block_comment_line_does_not_end_the_list(self):
        source = ("import MathCollab.A\n"
                  "  /- the quadratic endpoint -/\n"
                  "  MathCollab.B\n")
        self.assertEqual(verify.mathcollab_imports(source),
                         ["MathCollab.A", "MathCollab.B"])

    def test_comment_between_header_and_name(self):
        source = ("import -- pinned upstream\n"
                  "  MathCollab.A MathCollab.B\n")
        self.assertEqual(verify.mathcollab_imports(source),
                         ["MathCollab.A", "MathCollab.B"])

    def test_nested_block_comment_is_skipped_whole(self):
        source = ("import MathCollab.A /- outer /- inner -/ still -/ "
                  "MathCollab.B\n")
        self.assertEqual(verify.mathcollab_imports(source),
                         ["MathCollab.A", "MathCollab.B"])


if __name__ == "__main__":
    unittest.main()
