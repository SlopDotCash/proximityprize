"""pencil_tools_hex must refuse signed hex census masks instead of proceeding."""
import importlib.util
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/transfer_separating_inputs/pencil_tools.py"


class PencilToolsHexArgumentsTests(unittest.TestCase):
    def test_signed_hex_mask_refused(self):
        spec = importlib.util.spec_from_file_location("probe_under_test", SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "raw_16_2_97.txt").write_text(
                "g=3\n+5 a 50\n# done\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                module.run_penum(16, 2, 97, cache_dir=tmp)


if __name__ == "__main__":
    unittest.main()
