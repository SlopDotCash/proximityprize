#!/usr/bin/env python3
"""The MCA sampler must refuse a .lean --out before sampling.

A Lean source is a regular, unlinked, writable file, so it passed the
existing --out guard (symlink / non-regular / hard link / unwritable)
and the report write overwrote the source with JSON. The sibling
censuses already refuse a .lean output; the sampler must too.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/proximity_prize_mca_sampler.py"


class McaSamplerLeanOutput(unittest.TestCase):
    def run_probe(self, out):
        return subprocess.run(
            [sys.executable, str(PROBE), "--q", "101", "--n", "12",
             "--k", "2", "--pairs-per-family", "1", "--out", str(out)],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_existing_lean_source_refused_and_intact(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "Foo.lean"
            source.write_text("theorem x : True := trivial\n", encoding="utf-8")
            result = self.run_probe(source)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("--out", result.stderr)
            self.assertNotIn("eps_mca", result.stdout)
            self.assertEqual(source.read_text(encoding="utf-8"),
                             "theorem x : True := trivial\n")

    def test_new_lean_output_refused_before_sampling(self):
        with tempfile.TemporaryDirectory() as directory:
            for name in ("New.lean", "New.LEAN"):
                with self.subTest(name=name):
                    out = Path(directory) / name
                    result = self.run_probe(out)
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertNotIn("eps_mca", result.stdout)
                    self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
