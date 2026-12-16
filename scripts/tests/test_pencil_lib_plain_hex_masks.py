"""pencil_lib_hex must refuse signed hex census masks instead of proceeding."""
import importlib.util
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/transfer_identities/pencil_lib.py"


class PencilLibHexArgumentsTests(unittest.TestCase):
    def test_signed_hex_mask_refused(self):
        spec = importlib.util.spec_from_file_location("probe_under_test", SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        with tempfile.TemporaryDirectory() as tmp:
            raw = Path(tmp, "raw.txt")
            raw.write_text("+5 a 50\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                module.read_fibre_census(str(raw), 16, 2, 97)


if __name__ == "__main__":
    unittest.main()
