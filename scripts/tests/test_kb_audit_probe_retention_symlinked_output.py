"""A symlinked --output must not be written through by the retention audit.

The evidence/hard-link guards resolve the output path, so a symlink to a
tracked non-evidence file passed them and ``write_text`` overwrote the
link's target with the inventory JSON; a dangling symlink passed as a
new path and created its target. The link itself is refused, like the
other kb generators refuse linked outputs.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import audit_probe_retention


class SymlinkedOutputTests(unittest.TestCase):
    def run_main(self, output: Path) -> None:
        argv = ["audit_probe_retention.py", "--output", str(output)]
        with mock.patch.object(sys, "argv", argv), mock.patch.object(
            audit_probe_retention, "inventory", return_value={"records": []}
        ):
            audit_probe_retention.main()

    def test_symlink_to_existing_file_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            victim = Path(directory) / "README.md"
            victim.write_text("original\n", encoding="utf-8")
            output = Path(directory) / "inventory.json"
            output.symlink_to(victim)
            with self.assertRaises(SystemExit) as caught:
                self.run_main(output)
            self.assertIn("symlinked inventory output", str(caught.exception))
            self.assertEqual(victim.read_text(encoding="utf-8"), "original\n")
            self.assertTrue(output.is_symlink())

    def test_dangling_symlink_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / "created.json"
            output = Path(directory) / "inventory.json"
            output.symlink_to(target)
            with self.assertRaises(SystemExit) as caught:
                self.run_main(output)
            self.assertIn("symlinked inventory output", str(caught.exception))
            self.assertFalse(target.exists())

    def test_link_substituted_during_inventory_is_refused(self):
        for exists in (True, False):
            for link in ("symlink_to", "hardlink_to"):
                with self.subTest(exists=exists, link=link), \
                        tempfile.TemporaryDirectory() as directory:
                    victim = Path(directory) / "README.md"
                    victim.write_text("original\n", encoding="utf-8")
                    output = Path(directory) / "inventory.json"
                    if exists:
                        output.touch()

                    def scan():
                        output.unlink(missing_ok=True)
                        getattr(output, link)(victim)
                        return {"records": []}

                    argv = ["audit_probe_retention.py", "--output", str(output)]
                    with mock.patch.object(sys, "argv", argv), mock.patch.object(
                        audit_probe_retention, "inventory", side_effect=scan
                    ), self.assertRaises(SystemExit):
                        audit_probe_retention.main()
                    self.assertEqual(victim.read_text(encoding="utf-8"), "original\n")

    def test_existing_regular_file_is_truncated(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "inventory.json"
            output.write_text("x" * 1024, encoding="utf-8")
            self.run_main(output)
            self.assertEqual(output.read_text(encoding="utf-8"), '{\n  "records": []\n}\n')

    def test_plain_output_still_written(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "inventory.json"
            self.run_main(output)
            self.assertIn('"records": []', output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
