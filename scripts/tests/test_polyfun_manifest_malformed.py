"""The PolyFun checkers refuse a malformed lake-manifest by name.

Both wrappers read ``lake-manifest.json`` with a bare ``json.loads``:
a missing, non-UTF-8 or malformed manifest escaped as a traceback
instead of the named refusal the ``packagesDir`` check below it gives,
a duplicated ``packagesDir`` key silently kept whichever value came
last, and a NUL byte in ``packagesDir`` raised ``ValueError`` from
``Path.resolve`` past every guard. ``repair-lake-cache.py`` already
fails closed on the same manifest shapes.
"""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
CHECKERS = ("check-kernel-bypass.py", "check-writing.py")


def load_checker(filename):
    name = "polyfun_manifest_" + filename.replace("-", "_").removesuffix(".py")
    spec = importlib.util.spec_from_file_location(name, SCRIPTS / filename)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


class PolyfunManifestTests(unittest.TestCase):
    def run_checker(self, filename, manifest_bytes):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            if manifest_bytes is not None:
                (root / "lake-manifest.json").write_bytes(manifest_bytes)
            module = load_checker(filename)
            module.ROOT = root
            with self.assertRaises(SystemExit) as raised:
                module.polyfun_scripts()
            return str(raised.exception)

    def test_malformed_manifests_are_named_refusals(self):
        cases = [
            (None, "cannot read lake-manifest.json"),
            (b"{", "cannot read lake-manifest.json"),
            (b"\xff\xfe{}", "cannot read lake-manifest.json"),
            (b'{"packagesDir": ".lake/packages",'
             b' "packagesDir": "elsewhere"}',
             "cannot read lake-manifest.json"),
            (json.dumps({"packagesDir": "a\u0000b"}).encode(),
             "invalid packagesDir"),
        ]
        for filename in CHECKERS:
            for manifest, expected in cases:
                with self.subTest(filename=filename, manifest=manifest):
                    message = self.run_checker(filename, manifest)
                    self.assertIn(expected, message)
                    self.assertIn(filename, message)


if __name__ == "__main__":
    unittest.main()
