"""A cyclic MathCollab import must be refused, not recursed on forever.

The verifier walks imports depth-first before compiling anything. With
no visiting set, ``A`` importing ``B`` importing ``A`` recursed until
``RecursionError`` -- re-reading the cycle hundreds of times and naming
no module -- instead of reporting the broken module graph.
"""

import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest


VERIFY = Path(__file__).resolve().parents[1] / "integration" / "lewko" / "verify.py"
spec = importlib.util.spec_from_file_location("lewko_verify_cycle", VERIFY)
verify = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = verify
spec.loader.exec_module(verify)


def write_modules(root, modules):
    for name, text in modules.items():
        path = root / "MathCollab" / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


class LewkoImportCycleTests(unittest.TestCase):
    def test_cyclic_import_is_refused_naming_the_cycle(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)
            write_modules(source, {
                "A": "import MathCollab.B\n",
                "B": "import MathCollab.A\n",
            })
            with self.assertRaisesRegex(
                ValueError,
                r"cyclic MathCollab import: MathCollab\.A -> MathCollab\.B -> MathCollab\.A",
            ):
                verify.compile_order(source, "MathCollab.A")

    def test_self_import_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)
            write_modules(source, {"A": "import MathCollab.A\n"})
            with self.assertRaisesRegex(ValueError, r"cyclic MathCollab import"):
                verify.compile_order(source, "MathCollab.A")

    def test_acyclic_order_is_dependency_first_and_deduplicated(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)
            write_modules(source, {
                "A": "import MathCollab.B MathCollab.C\n",
                "B": "import MathCollab.C\n",
                "C": "",
            })
            self.assertEqual(
                verify.compile_order(source, "MathCollab.A"),
                ["MathCollab.C", "MathCollab.B", "MathCollab.A"],
            )


if __name__ == "__main__":
    unittest.main()
