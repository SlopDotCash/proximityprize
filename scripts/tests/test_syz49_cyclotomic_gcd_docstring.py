"""syz49 cyclotomic gcd probe docstring escape validation.

The module docstring contains invalid escape sequences, which emit a
SyntaxWarning on compile (and will become a SyntaxError in a future
Python). Making it a raw string preserves the text exactly."""
import unittest
import warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_syz49_cyclotomic_gcd.py"


class Syz49CyclotomicGcdDocstring(unittest.TestCase):
    def test_compiles_without_syntax_warning(self):
        source = PROBE.read_text(encoding="utf-8")
        with warnings.catch_warnings():
            warnings.simplefilter("error", SyntaxWarning)
            compile(source, str(PROBE), "exec")


if __name__ == "__main__":
    unittest.main()
