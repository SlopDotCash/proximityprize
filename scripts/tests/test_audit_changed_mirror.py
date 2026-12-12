"""A reused audit mirror must not keep loading files from a previous cache."""
import contextlib
from importlib import import_module
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
audit = import_module("audit-changed-modules")


class MirrorRefresh(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.old = self.root / "old"
        self.lake = self.root / "new"
        self.new = self.lake / "build/lib/lean"
        self.work = self.root / "work"
        self.mirror = self.work / "mirror"
        for library in (self.old, self.new):
            (library / "ArkLib").mkdir(parents=True)

    def test_cache_move_loses_missing_files_and_keeps_private_outputs(self):
        missing = ["ArkLib.olean", "ArkLib/Dep.olean", "ArkLib/Foo.Bar.ir.sig"]
        for name in missing + ["ArkLib/Foo.Bar.olean"]:
            (self.old / name).write_bytes(b"old")
        audit.mirror_cache(self.old, self.mirror, set())
        (self.mirror / "ArkLib/Private.olean").write_bytes(b"private")
        (self.new / "ArkLib/Foo.Bar.olean").write_bytes(b"new")
        audit.mirror_cache(self.new, self.mirror, set())
        for name in missing:
            self.assertFalse((self.mirror / name).is_symlink())
            self.assertEqual((self.old / name).read_bytes(), b"old")
        self.assertEqual((self.mirror / "ArkLib/Private.olean").read_bytes(), b"private")
        self.assertEqual((self.mirror / "ArkLib/Foo.Bar.olean").read_bytes(), b"new")

    def test_rebuild_and_private_umbrella_drop_previous_links(self):
        for name in ("ArkLib.ir.sig", "ArkLib/Foo.olean", "ArkLib/Foo.ir.sig"):
            (self.old / name).write_bytes(b"old")
        audit.mirror_cache(self.old, self.mirror, set())
        (self.mirror / "ArkLib.olean").write_bytes(b"private")
        audit.mirror_cache(self.old, self.mirror, {"ArkLib/Foo.lean"})
        self.assertEqual((self.mirror / "ArkLib.olean").read_bytes(), b"private")
        self.assertEqual(list((self.mirror / "ArkLib").iterdir()), [])
        self.assertFalse((self.mirror / "ArkLib.ir.sig").is_symlink())

    def test_sweep_refreshes_links_even_when_nothing_needs_compiling(self):
        source = "ArkLib/Research/Client.lean"
        (self.root / source).parent.mkdir(parents=True)
        (self.root / source).write_text("def a := 1\n", encoding="utf-8")
        (self.old / "ArkLib/Dep.olean").write_bytes(b"old")
        audit.mirror_cache(self.old, self.mirror, set())
        (self.new / "ArkLib/Dep.olean").write_bytes(b"new")

        def sweep(*_args):
            self.assertEqual((self.mirror / "ArkLib/Dep.olean").read_bytes(), b"new")
            return 1, []

        with patch.object(audit, "git_paths", side_effect=[[source], []]), \
                patch.object(audit, "axiom_sweep", side_effect=sweep) as invoke, \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(audit.run(self.root, "HEAD", self.lake, self.work, 1,
                                       ("ArkLib/Research/",), 60, keep=True, axioms=True), 0)
        invoke.assert_called_once()
