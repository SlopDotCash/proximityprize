"""Output validation for the sixteen-lines star verify generator.

The seed output was opened for writing unchecked, so naming
the probe itself, its sibling line_verify.py, a Lean source or
a symlink truncated that file; a directory or missing parent
tracebacked in open()."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sixteen_lines/star_verify.py"


class StarVerifyOutput(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=PROBE.parent,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [(), ('a', 'b')]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_source_and_alias_outputs_refused(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            link = Path(tmp) / "seed.txt"
            link.symlink_to(Path(tmp) / "elsewhere.txt")
            original = Path(tmp) / "source.txt"
            original.write_text("retain")
            alias = Path(tmp) / "alias.txt"
            alias.hardlink_to(original)
            for out in [str(alias), str(Path(tmp) / "Source.LEAN"), str(PROBE), str(PROBE.with_name("line_verify.py")),
                        tmp, str(link), str(Path(tmp) / "seed.lean"),
                        str(Path(tmp) / "missing" / "seed.txt")]:
                with self.subTest(out=out):
                    self.assert_refused(out)
            self.assertEqual(original.read_text(), "retain")


if __name__ == "__main__":
    unittest.main()
