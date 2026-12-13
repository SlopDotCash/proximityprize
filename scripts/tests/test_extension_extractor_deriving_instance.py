import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import extract_downstream_extensions as extractor


class DerivingInstanceTests(unittest.TestCase):
    def source(self):
        return (
            "namespace Foo\n"
            "def bar := 1\n"
            "deriving instance Repr for Foo\n"
            "def baz := 2\n"
            "end Foo\n"
        )

    def test_deriving_instance_is_its_own_command(self):
        source = self.source()
        commands = extractor.parse_commands(source)
        self.assertEqual(
            [command.kind for command in commands],
            ["namespace", "def", "deriving", "def", "end"],
        )
        deriving = commands[2]
        self.assertEqual(source[deriving.start:deriving.end], "deriving instance Repr for Foo\n")
        self.assertNotIn("deriving", source[commands[1].start:commands[1].end])

    def test_pruning_previous_declaration_keeps_deriving_instance(self):
        source = self.source()
        bar = extractor.parse_commands(source)[1]
        kept = source[:bar.start] + source[bar.end:]
        self.assertIn("deriving instance Repr for Foo\n", kept)
        self.assertEqual(
            [command.kind for command in extractor.parse_commands(kept)],
            ["namespace", "deriving", "def", "end"],
        )

    def test_deriving_clause_stays_with_structure(self):
        source = "structure Box where\n  value : Nat\nderiving Inhabited\n"
        commands = extractor.parse_commands(source)
        self.assertEqual([command.kind for command in commands], ["structure"])
        self.assertIn("deriving Inhabited", source[commands[0].start:commands[0].end])


if __name__ == "__main__":
    unittest.main()
