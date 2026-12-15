"""find_dedup_candidates must refuse abbreviated arguments.

argparse accepts any unambiguous prefix by default, so ``--min 2`` ran
as ``--min-group``, ``--doc 0.5`` as ``--doc-threshold``, ``--ou x``
as ``--out`` and ``--hel`` as ``--help``. Exact spellings only,
matching the rule sibling scripts use.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1] / "kb"
          / "find_dedup_candidates.py")


class AbbreviatedArgumentTests(unittest.TestCase):
    def test_abbreviated_arguments_are_refused(self):
        for argv in (["--min", "2"], ["--doc", "0.5"], ["--ou", "x.md"],
                     ["--hel"]):
            with self.subTest(argv=argv), \
                    tempfile.TemporaryDirectory() as directory:
                result = subprocess.run(
                    [sys.executable, str(SCRIPT), *argv],
                    capture_output=True, text=True, cwd=directory)
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
