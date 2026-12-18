"""Import migration must preserve a CRLF file's line endings.

`main()` read each downstream source with `Path.read_text()`, whose
universal-newline decoding turns CRLF into LF, and wrote the result back
the same way -- so migrating one import rewrote every line ending in the
file, not just the import name.
"""
import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import remap_downstream_imports as remap


class RemapCrlfTests(unittest.TestCase):
    def test_migration_preserves_crlf_line_endings(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts/integration").mkdir(parents=True)
            (root / "scripts/integration/downstream-extensions.json").write_text(
                json.dumps({"ArkLib.Old": "ProximityPrize.Extensions.Old"}),
                encoding="utf-8")
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Canonical.lean"]}),
                encoding="utf-8")
            (root / "ArkLib").mkdir()
            canonical = root / "ArkLib/Canonical.lean"
            canonical.write_bytes(b"import ArkLib.Old\r\n")
            client = root / "ArkLib/Client.lean"
            client.write_bytes(
                b"import ArkLib.Old\r\n\r\ntheorem client : True := trivial\r\n")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "add", "ArkLib"], cwd=root, check=True)
            with patch.object(remap, "ROOT", root), \
                    patch.object(sys, "argv", ["remap"]), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(remap.main(), 0)
            self.assertEqual(
                client.read_bytes(),
                b"import ArkLib.Extensions.Old\r\n"
                b"\r\ntheorem client : True := trivial\r\n")
            # The canonical module is never rewritten, CRLF included.
            self.assertEqual(canonical.read_bytes(), b"import ArkLib.Old\r\n")


if __name__ == "__main__":
    unittest.main()
