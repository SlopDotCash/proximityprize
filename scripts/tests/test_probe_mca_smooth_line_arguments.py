"""probe_mca_smooth_line must refuse invalid arguments instead of proceeding."""
import unittest


class ProbeMcaSmoothLineAssertionsArgumentsTests(unittest.TestCase):
    def test_invalid_arguments_refused(self):
        import os
        import subprocess
        import sys
        import tempfile
        from pathlib import Path

        script = Path(__file__).resolve().parents[2] / "scripts/probes/probe_mca_smooth_line.py"
        with tempfile.TemporaryDirectory() as tmp:
            args = [a.replace("{tmp}", tmp) for a in []]
            result = subprocess.run(
                [sys.executable, *['-O'], str(script), *args],
                capture_output=True, text=True, timeout=60,
                env={**os.environ, **{}},
            )
            self.assertFalse(Path(tmp, "table.txt").exists())
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('assertions', result.stderr)


if __name__ == "__main__":
    unittest.main()
