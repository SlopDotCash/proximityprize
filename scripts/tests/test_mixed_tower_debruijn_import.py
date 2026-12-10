"""The de Bruijn check must import its sibling probe, not a /tmp namesake.

``mixed_tower_debruijn_check.py`` is an independent verification of the
results produced by the ``mixed_tower_probe.py`` next to it.  Putting the
world-writable ``/tmp`` ahead of the script's own directory on ``sys.path``
means a stale or planted ``/tmp/mixed_tower_probe.py`` silently replaces
the code under verification, so the check would verify foreign code while
reporting on the in-tree probe.
"""

from __future__ import annotations

import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CHECK = REPO_ROOT / "docs" / "kb" / "mixed-tower-probes" / "mixed_tower_debruijn_check.py"
SIBLING = CHECK.with_name("mixed_tower_probe.py")
TMP_NAMESAKE = Path("/tmp/mixed_tower_probe.py")

NAMESAKE_SOURCE = '''
MARKER = "tmp-namesake"
def find_prime_1mod(*a, **k): raise AssertionError(MARKER)
def primitive_root_of_unity(*a, **k): raise AssertionError(MARKER)
def e1_fiber_exhaustive(*a, **k): raise AssertionError(MARKER)
def e1_fiber_mitm(*a, **k): raise AssertionError(MARKER)
def power_matrix(*a, **k): raise AssertionError(MARKER)
def predicted_family(*a, **k): raise AssertionError(MARKER)
def min_allowed(*a, **k): raise AssertionError(MARKER)
'''


class MixedTowerImportTest(unittest.TestCase):
    def test_tmp_namesake_does_not_shadow_sibling_probe(self) -> None:
        if TMP_NAMESAKE.exists():
            self.skipTest("/tmp/mixed_tower_probe.py already exists; not overwriting it")
        TMP_NAMESAKE.write_text(NAMESAKE_SOURCE, encoding="utf-8")
        try:
            probe = (
                "import importlib.util, sys\n"
                f"spec = importlib.util.spec_from_file_location('check', {str(CHECK)!r})\n"
                "module = importlib.util.module_from_spec(spec)\n"
                "spec.loader.exec_module(module)\n"
                "print(sys.modules['mixed_tower_probe'].__file__)\n"
            )
            result = subprocess.run(
                [sys.executable, "-c", probe],
                capture_output=True,
                text=True,
                timeout=60,
            )
        finally:
            TMP_NAMESAKE.unlink(missing_ok=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), str(SIBLING))


if __name__ == "__main__":
    unittest.main()
