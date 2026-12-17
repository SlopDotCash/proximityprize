"""Emit-path validation for the drdos Farkas closure probe.

``--emit-json ''`` (or ``--emit-lean ''``) was silently ignored: the
probe ran its full certificate generation, wrote no file, and exited
0.  Giving both flags the same path wrote the JSON and then
overwrote it with the Lean output.  A path in a missing directory
was only discovered after generation, as a traceback.

The parser also lacked ``allow_abbrev=False``, so unambiguous
abbreviations such as ``--emit-l PATH`` and ``--emit-j PATH`` were
silently accepted as ``--emit-lean``/``--emit-json`` and wrote the
certificate file under a spelling no document uses, and ``--h``
printed help.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/drdos_farkas_closure.py"


class DrdosEmitArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=300,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("CERTS VERIFIED", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_aliases_rejected_before_overwriting_existing_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "certificate"
            path.write_text("previous")
            symlink, hardlink = Path(tmp) / "link", Path(tmp) / "alias"
            symlink.symlink_to(path)
            hardlink.hardlink_to(path)
            for alias in (symlink, hardlink):
                with self.subTest(alias=alias.name):
                    self.assert_refused("--emit-json", str(path), "--emit-lean", str(alias))
                    self.assertEqual(path.read_text(), "previous")

    def test_abbreviated_arguments_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = str(Path(tmp) / "out.txt")
            for args in [("--emit-l", out), ("--emit-j", out),
                         ("--emit-lea", out), ("--emit-jso", out),
                         ("--h",), ("--he",), ("--hel",)]:
                with self.subTest(args=args):
                    result = subprocess.run(
                        [sys.executable, str(PROBE), *args],
                        capture_output=True, text=True, timeout=300,
                    )
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("usage:", result.stderr)
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertFalse(Path(out).exists())

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=300,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--emit-lean", result.stdout)
                self.assertIn("--emit-json", result.stdout)

    def test_invalid_emit_paths_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            same = str(Path(tmp) / "out.txt")
            for args in [("--emit-json", ""), ("--emit-lean", ""),
                         ("--emit-json", same, "--emit-lean", same),
                         ("--emit-json", "/nonexistent-dir-xyz/out.json")]:
                with self.subTest(args=args):
                    self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
