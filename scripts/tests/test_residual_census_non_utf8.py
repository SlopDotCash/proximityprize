#!/usr/bin/env python3
"""Non-UTF-8 Lean sources must fail the residual census, not shrink it.

`parse_file` decoded with ``errors="replace"``, so a stray byte in
``def FooResidual : Prop`` turned the result type into ``Pr�p`` and the
residual silently left the strict census (total dropped, exit 0). A
non-UTF-8 filename likewise reached the JSON writer as surrogates and
crashed after truncating the previous census.
"""
import contextlib
import errno
import io
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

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
            bad = folder.resolve() / os.fsdecode(b"Bad\xff.lean")
            try:
                bad.write_bytes(b"def FooResidual : Prop := True\n")
            except OSError as error:
                if error.errno != errno.EILSEQ:
                    raise
                # APFS cannot store this name. Feed the same surrogate-escaped
                # path to the census at the directory enumeration boundary.
                with patch.object(sys, "path", [str(SCRIPT.parent), *sys.path]):
                    import residual_census
                out = root / "census.json"
                out.write_text("previous census\n", encoding="utf-8")
                args = [str(SCRIPT), "--root", str(root), "--out", str(out)]
                stderr = io.StringIO()
                # collect() walks the directory and checks each file before
                # rejecting an unencodable path. Simulate only this entry.
                fixture = folder / "Valid.lean"
                fixture.write_text("def FooResidual : Prop := True\n", encoding="utf-8")
                original_stat = Path.stat

                def stat_file(path, *args, **kwargs):
                    return original_stat(fixture if path == bad else path, *args, **kwargs)

                with patch.object(os, "walk", return_value=[(bad.parent, [], [bad.name])]), \
                        patch.object(Path, "stat", stat_file), \
                        patch.object(sys, "argv", args), contextlib.redirect_stderr(stderr):
                    self.assertEqual(residual_census.main(), 2)
                diagnostic = stderr.getvalue()
            else:
                result, out = self.run_census(root)
                self.assertEqual(result.returncode, 2, result.stdout)
                diagnostic = result.stderr
            self.assertIn("filename is not valid UTF-8", diagnostic)
            self.assertNotIn("Traceback", diagnostic)
            self.assertEqual(out.read_text(encoding="utf-8"),
                             "previous census\n")


if __name__ == "__main__":
    unittest.main()
