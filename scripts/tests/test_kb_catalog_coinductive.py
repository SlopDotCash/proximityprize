import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_declarations import parse_file


def decls(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "X.lean"
        path.write_text(source, encoding="utf-8")
        return [(d["kind"], d["name"], d["namespace"]) for d in parse_file(path)]


class CoinductiveTests(unittest.TestCase):
    def test_coinductive_catalogued(self):
        self.assertEqual(
            decls("coinductive Even : Nat -> Prop where\n  | zero : Even 0\n"),
            [("coinductive", "Even", "")],
        )

    def test_wrapped_coinductive_name(self):
        self.assertEqual(
            decls("coinductive\n  Even : Nat -> Prop where\n"),
            [("coinductive", "Even", "")],
        )


if __name__ == "__main__":
    unittest.main()
