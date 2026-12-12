#!/usr/bin/env python3
"""Non-UTF-8 Lean sources must fail the residual census, not shrink it.

`parse_file` decoded with ``errors="replace"``, so a stray byte in
``def FooResidual : Prop`` turned the result type into ``Pr�p`` and the
residual silently left the strict census (total dropped, exit 0). A
non-UTF-8 filename likewise reached the JSON writer as surrogates and
crashed after truncating the previous census.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "residual_census.py"


class ResidualCensusNonUtf8Tests(unittest.TestCase):
    def run_census(self, root: Path):
        out = root / "census.json"
        out.write_text("previous census\n", encoding="utf-8")
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--out", str(out)],
            capture_output=True, text=True)
        return result, out

    def test_non_utf8_source_fails_and_preserves_previous_census(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "ArkLib" / "Data" / "A.lean"
            source.parent.mkdir(parents=True)
            source.write_bytes(b"def FooResidual : Pr\xffp := True\n")
            result, out = self.run_census(root)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("A.lean", result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(out.read_text(encoding="utf-8"),
                             "previous census\n")

    @unittest.skipUnless(os.name == "posix", "byte filenames need POSIX")
    def test_non_utf8_filename_fails_and_preserves_previous_census(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = root / "ArkLib" / "Data"
            folder.mkdir(parents=True)
            fd = os.open(os.path.join(os.fsencode(folder), b"Bad\xff.lean"),
                         os.O_CREAT | os.O_WRONLY)
            os.write(fd, b"def FooResidual : Prop := True\n")
            os.close(fd)
            result, out = self.run_census(root)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(out.read_text(encoding="utf-8"),
                             "previous census\n")


if __name__ == "__main__":
    unittest.main()
