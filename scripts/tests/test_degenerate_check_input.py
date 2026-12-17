"""Input validation for the degenerate quartet checker.

An empty hits list (or one where every hit is planar) printed
"0 of 0 degenerate systems" and exited 0, checking nothing;
malformed JSON tracebacked and extra arguments were ignored.
"""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_mca_eighth/degenerate_check.py"


class DegenerateCheckInput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_quartet_after_valid_hit_refused_before_output(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "input.json"
            source = PROBE.with_name("quartets_n32_D5_442.json")
            for invalid in (0, False, -1, 32):
                data = json.loads(source.read_text())
                group = data["hits"][-1]["E"]["01"]
                group[0] = group[1] if invalid is not False and invalid == 0 else invalid
                path.write_text(json.dumps(data))
                with self.subTest(invalid=invalid):
                    self.assert_refused(str(path))

    def test_bad_input_refused_before_checking(self):
        with tempfile.TemporaryDirectory() as folder:
            def write(name, text):
                path = Path(folder) / name
                path.write_text(text)
                return str(path)
            cases = [
                write("empty.json", json.dumps({"n": 16, "D": 2, "hits": []})),
                write("planar.json", json.dumps(
                    {"n": 16, "D": 2, "hits": [{"planar": True}]})),
                write("bad.json", "not json"),
                write("shape.json", json.dumps({"n": 16})),
                write("hit.json", json.dumps(
                    {"n": 16, "D": 2, "hits": [{"planar": False}]})),
                str(Path(folder) / "missing.json"),
            ]
            for path in cases:
                with self.subTest(path=path):
                    self.assert_refused(path)
            self.assert_refused(cases[0], "extra")
            self.assert_refused()


if __name__ == "__main__":
    unittest.main()
