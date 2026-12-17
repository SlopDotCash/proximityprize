"""Refuse extra arguments to the structured list profile closure search probe."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/structured_list_profile/closure_search.py"


class TestClosureSearchExtraArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")

    def test_arguments_refused(self):
        for args in [['arg', 'arg', 'arg', 'arg', 'extra'], ['arg', 'arg', 'arg', 'arg', 'extra', 'more'], []]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
