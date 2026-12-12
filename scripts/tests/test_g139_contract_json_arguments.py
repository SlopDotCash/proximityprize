"""JSON-argument handling for the G139 arithmetic contract verifier.

A missing ``--result-json`` file, an empty ``--verify-json`` object,
and a non-object JSON document all died with tracebacks
(FileNotFoundError/KeyError/TypeError) instead of a clean refusal, and
passing the same file as both the result and the independent verifier
was accepted as an input shape even though the second check is meant
to be independent.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/verify_g139_n2e30_arithmetic_contract.py"


class G139ContractJsonArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_missing_malformed_and_colliding_json_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty.json"
            empty.write_text("{}")
            array = Path(directory) / "array.json"
            array.write_text("[]")
            for args in [("--result-json", str(Path(directory) / "absent.json")),
                         ("--verify-json", str(empty)),
                         ("--result-json", str(array)),
                         ("--result-json", str(empty),
                          "--verify-json", str(empty))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
