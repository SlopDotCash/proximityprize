"""blueprint-ci must refuse an output argument its command does not take.

Only ``stage-artifact`` takes an output directory; ``render <path>``
(or ``wait-for-success <path>``) silently dropped the extra argument
and ran anyway, so a mistyped invocation rendered or waited instead
of failing at the command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "blueprint-ci.py"


class StrayOutputTests(unittest.TestCase):
    def test_render_refuses_an_output_argument(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "render", "some-output"],
                capture_output=True, text=True, cwd=directory)
        self.assertEqual(result.returncode, 2,
                         result.stdout + result.stderr)

    def test_wait_refuses_an_output_argument(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "wait-for-success", "some-output"],
                capture_output=True, text=True, cwd=directory)
        self.assertEqual(result.returncode, 2,
                         result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
