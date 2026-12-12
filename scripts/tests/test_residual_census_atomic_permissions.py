"""Atomic census outputs must not become owner-only files.

`atomic_write_text` publishes via `tempfile.mkstemp`, which creates the
temp file mode 0600, and renames it over the destination.  The generated
census JSON and wiki ledger are ordinary repo files (0644); after one
regeneration they silently became owner-only, so other users/processes
sharing the checkout (and artifact readers) could no longer read them.
"""

import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census


@unittest.skipUnless(os.name == "posix", "file modes need POSIX")
class AtomicPermissionsTest(unittest.TestCase):
    def test_existing_mode_is_preserved(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "census.json"
            path.write_text("old\n", encoding="utf-8")
            os.chmod(path, 0o640)
            residual_census.atomic_write_text(path, "new\n")
            self.assertEqual(path.read_text(encoding="utf-8"), "new\n")
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o640)

    def test_new_output_is_readable(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "census.json"
            residual_census.atomic_write_text(path, "new\n")
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o644)

    def test_link_replacement_does_not_copy_the_target_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "census.json"
            target = Path(tmp) / "tool"
            target.write_text("keep", encoding="utf-8")
            target.chmod(0o755)
            path.symlink_to(target)
            residual_census.atomic_write_text(path, "new\n")
            self.assertFalse(path.is_symlink())
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o644)
            self.assertEqual(target.read_text(encoding="utf-8"), "keep")


if __name__ == "__main__":
    unittest.main()
