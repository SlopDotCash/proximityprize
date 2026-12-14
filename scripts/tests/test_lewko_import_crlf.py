import importlib.util
import unittest
from pathlib import Path

VERIFY = (
    Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
)
spec = importlib.util.spec_from_file_location("lewko_verify", VERIFY)
lewko = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lewko)


class LewkoImportCrlfTests(unittest.TestCase):
    def test_crlf_continuation_module_is_kept(self):
        text = "import MathCollab.A\r\n MathCollab.B\r\n\r\ndef x := 1\r\n"
        self.assertEqual(
            lewko.mathcollab_imports(text), ["MathCollab.A", "MathCollab.B"]
        )

    def test_crlf_blank_line_ends_import(self):
        text = "import\r\n\r\nMathCollab.A\r\n"
        self.assertEqual(lewko.mathcollab_imports(text), [])

    def test_crlf_next_command_ends_import(self):
        text = "import MathCollab.A\r\ndef x := 1\r\n"
        self.assertEqual(lewko.mathcollab_imports(text), ["MathCollab.A"])


if __name__ == "__main__":
    unittest.main()
