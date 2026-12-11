"""Argument tests for the mu64 prefix-locator P1 census probe.

The probe's only argument is the worker count for a long exact census.
Parsing it with ``atoi`` turned a mistyped ``1x`` into a full census with
one worker and silently ignored extra arguments, so a run could print
``DONE`` for a different execution than the one requested.  Malformed
worker counts must be refused before any searching starts.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest

SOURCE = (
    Path(__file__).resolve().parents[1]
    / "probes" / "probe_rate_quarter_mu64_prefix_locator_p1.cpp"
)


def find_cpp_compiler() -> str | None:
    for candidate in [os.environ.get("CXX"), "c++", "g++", "clang++"]:
        if candidate and shutil.which(candidate):
            return candidate
    return None


class Mu64PrefixLocatorP1Arguments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cxx = find_cpp_compiler()
        if not cxx:
            raise unittest.SkipTest("C++ compiler (c++, g++, or clang++) not available")
        cls.tmp = tempfile.TemporaryDirectory(prefix="mu64-p1-test-")
        cls.exe = Path(cls.tmp.name) / "mu64_prefix_p1"
        subprocess.run(
            [cxx, "-O2", "-std=c++17", "-pthread", str(SOURCE), "-o", str(cls.exe)],
            check=True, capture_output=True, text=True, timeout=300,
        )

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_malformed_workers_refused(self):
        for args in [("1x",), ("x",), ("",), ("0",), ("-1",), ("1025",),
                     ("99999999999999999999",), ("2", "extra"), ("2", "3")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [str(self.exe), *args],
                    capture_output=True, text=True, timeout=30,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("DONE", result.stdout)
                self.assertNotIn("precompute", result.stdout)
                self.assertIn("usage:", result.stderr)

    def test_valid_workers_starts_census(self):
        # The full census takes minutes; only check that a valid worker
        # count is accepted (the process keeps running instead of being
        # refused), then stop it.  No DONE claim is made here.
        proc = subprocess.Popen(
            [str(self.exe), "2"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        try:
            time.sleep(3)
            self.assertIsNone(proc.poll(), "valid worker count was refused")
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=10)
            proc.stdout.close()
            proc.stderr.close()


if __name__ == "__main__":
    unittest.main()
