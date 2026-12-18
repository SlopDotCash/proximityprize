"""A duplicated flagship manifest entry is one declaration.

Keeping both copies of a duplicated line (or the same entry under a
redundantly quoted spelling) emitted its `#print axioms` twice,
printed its OK line twice, and inflated the final "all N flagship
declarations" count, so the audit reported more declarations checked
than the manifest actually pins.
"""
import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import axiom_audit


class DuplicateEntriesTest(unittest.TestCase):
    def test_duplicate_entry_is_audited_and_counted_once(self):
        manifest_text = (
            "ArkLib.Foo ProximityGap.flagship\n"
            "ArkLib.Foo ProximityGap.flagship\n"
            "«ArkLib».«Foo» «ProximityGap».«flagship»\n"
        )
        output = "'ProximityGap.flagship' depends on axioms: [propext]\n"
        generated = []

        def fake_run(args, **kwargs):
            generated.append(Path(args[-1]).read_text(encoding="utf-8"))
            return subprocess.CompletedProcess(args, 0, output, "")

        with tempfile.TemporaryDirectory() as folder:
            manifest = Path(folder) / "flagships.txt"
            manifest.write_text(manifest_text, encoding="utf-8")
            out = io.StringIO()
            err = io.StringIO()
            with patch.object(axiom_audit, "MANIFEST", manifest), \
                    patch.object(axiom_audit.subprocess, "run",
                                 side_effect=fake_run), \
                    patch.object(axiom_audit.sys, "argv",
                                 ["axiom_audit.py"]), \
                    contextlib.redirect_stdout(out), \
                    contextlib.redirect_stderr(err):
                code = axiom_audit.main()
        self.assertEqual(code, 0, err.getvalue())
        self.assertEqual(generated[0].count("#print axioms"), 1)
        self.assertEqual(generated[0].count("import ArkLib.Foo\n"), 1)
        self.assertEqual(out.getvalue().count("OK ProximityGap.flagship"), 1)
        self.assertIn("all 1 flagship declarations", out.getvalue())


if __name__ == "__main__":
    unittest.main()
