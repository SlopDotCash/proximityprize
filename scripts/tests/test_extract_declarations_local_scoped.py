"""Local and scoped instances belong in the declaration catalog."""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


class LocalScopedInstanceTests(unittest.TestCase):
    def test_local_and_scoped_instances_are_catalogued(self):
        source = (
            "namespace Demo\n"
            "local instance localThing : NeZero 1 := ⟨by norm_num⟩\n"
            "scoped instance : MetricSpace Nat where\n"
            "instance plainThing : NeZero 2 := ⟨by norm_num⟩\n"
            "end Demo\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Demo.lean"
            path.write_text(source, encoding="utf-8")
            decls = extract_declarations.parse_file(path)
        self.assertEqual(
            [(d["kind"], d["name"]) for d in decls],
            [
                ("instance", "Demo.localThing"),
                ("instance", "Demo._anon_instance_3"),
                ("instance", "Demo.plainThing"),
            ],
        )


if __name__ == "__main__":
    unittest.main()
