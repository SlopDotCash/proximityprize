"""Compiling a dotted-stem module must not delete a sibling's outputs.

`ArkLib/Foo.Bar.lean` is the module `ArkLib.«Foo.Bar»`; its mirror target
stem is `Foo.Bar`.  `compile_module` cleared stale outputs with a
`Foo.Bar.*` glob, which also matches `Foo.Bar.Baz.olean` — the compiled
output of the distinct module `ArkLib.«Foo.Bar.Baz»`
(`ArkLib/Foo.Bar.Baz.lean`) sharing the mirror directory.  Recompiling
`Foo.Bar` in a kept mirror silently deleted `Foo.Bar.Baz`'s compiled
module, so a later importer (or the axiom sweep) lost it.
"""

import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "audit", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class DottedSiblingTest(unittest.TestCase):
    def test_compile_keeps_sibling_module_outputs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "root"
            source = root / "ArkLib" / "Foo.Bar.lean"
            source.parent.mkdir(parents=True)
            source.write_text("theorem t : True := trivial\n", encoding="utf-8")
            mirror = Path(directory) / "mirror"
            sibling = mirror / "ArkLib" / "Foo.Bar.Baz.olean"
            sibling.parent.mkdir(parents=True)
            sibling.write_text("compiled sibling", encoding="utf-8")
            stale = mirror / "ArkLib" / "Foo.Bar.olean"
            stale.write_text("stale", encoding="utf-8")
            # A previously mirrored signature must be unlinked before
            # Lean writes the replacement. Never write through to Lake.
            library = Path(directory) / "library"
            cached = library / "ArkLib" / "Foo.Bar.ir.sig"
            cached.parent.mkdir(parents=True)
            cached.write_text("shared", encoding="utf-8")
            signature = mirror / "ArkLib" / cached.name
            audit.mirror_cache(library, mirror, {"ArkLib/Foo.Bar.lean"})
            self.assertFalse(signature.is_symlink())
            signature.symlink_to(cached)
            logs = Path(directory) / "logs"
            logs.mkdir()

            def fake_run(command, **_kwargs):
                self.assertFalse(signature.is_symlink())
                signature.write_text("fresh", encoding="utf-8")
                Path(command[command.index("-o") + 1]).write_text(
                    "fresh", encoding="utf-8")
                return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

            with patch.object(audit.subprocess, "run", side_effect=fake_run):
                _src, code, _secs, _errors = audit.compile_module(
                    root, "ArkLib/Foo.Bar.lean", mirror, logs, {}, 60)
            self.assertEqual(code, 0)
            self.assertEqual(cached.read_text(encoding="utf-8"), "shared")
            self.assertTrue(sibling.is_file())
            self.assertEqual(sibling.read_text(encoding="utf-8"), "compiled sibling")
            self.assertEqual(stale.read_text(encoding="utf-8"), "fresh")


if __name__ == "__main__":
    unittest.main()
