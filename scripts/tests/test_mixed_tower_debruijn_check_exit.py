"""The de Bruijn check must exit nonzero when its own verdict fails.

``mixed_tower_debruijn_check.py`` printed ``<-- VIOLATION`` (and converse
``FAILURES``) but ``main()`` returned ``None`` and the script exited 0, so
a caller chaining on the exit status read a failed verification as a
pass.  These tests stub the sibling probe and numpy so the verdict paths
run without the exhaustive census.
"""
import importlib.util
import sys
import types
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECK = ROOT / "docs/kb/mixed-tower-probes/mixed_tower_debruijn_check.py"


def load_check(members24, members36):
    numpy_stub = types.ModuleType("numpy")

    class _Rng:
        def permutation(self, count):
            return list(range(count))

        def integers(self, low, high):
            return 0

    numpy_stub.random = types.SimpleNamespace(default_rng=lambda seed: _Rng())

    probe_stub = types.ModuleType("mixed_tower_probe")
    probe_stub.find_prime_1mod = lambda modulus, start: 73
    probe_stub.primitive_root_of_unity = lambda n, p: 1
    probe_stub.e1_fiber_exhaustive = lambda n, p, z: members24
    probe_stub.e1_fiber_mitm = lambda n, p, z: members36
    probe_stub.power_matrix = lambda *args: None
    probe_stub.predicted_family = lambda n, t: []
    probe_stub.min_allowed = lambda n, t: []

    saved = {name: sys.modules.get(name) for name in ("numpy", "mixed_tower_probe")}
    sys.modules["numpy"] = numpy_stub
    sys.modules["mixed_tower_probe"] = probe_stub
    try:
        spec = importlib.util.spec_from_file_location(
            "mixed_tower_debruijn_check_under_test", CHECK)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    finally:
        for name, previous in saved.items():
            if previous is None:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = previous
    return module


class MixedTowerDebruijnCheckExit(unittest.TestCase):
    def test_undecomposable_member_fails_the_check(self):
        # A single set bit is not a union of mu_2 pairs / mu_3 triples.
        module = load_check([1], [])
        self.assertEqual(module.main(), 1)

    def test_clean_verdict_still_passes(self):
        module = load_check([0], [0])
        self.assertEqual(module.main(), 0)


if __name__ == "__main__":
    unittest.main()
