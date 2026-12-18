"""Regression: Lewko verify refuses duplicate/abbreviated scalar options.

Plain argparse ``store`` is last-wins, so a repeated scalar option
silently re-aimed the run at the second value and dropped the first,
and an abbreviated spelling such as ``--sourc`` was accepted.
"""
import argparse
import ast
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RUNNER = ROOT / "scripts/integration/lewko/verify.py"

def load_action():
    tree = ast.parse(RUNNER.read_text(encoding="utf-8"))
    nodes = [n for n in tree.body if isinstance(n, ast.ClassDef)
             and n.name == "_SingleValueAction"]
    assert nodes, "_SingleValueAction missing from runner"
    ns = {"argparse": argparse}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(RUNNER), "exec"), ns)
    return ns["_SingleValueAction"]

def make_parser():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--source", action=load_action(), required=True)
    return parser

class DuplicateOptions(unittest.TestCase):
    def test_duplicate_scalar_refused(self):
        for argv in (
            ['--source', 'a', '--source', 'b'],
        ):
            with self.subTest(argv=argv):
                with self.assertRaises(SystemExit) as ctx:
                    make_parser().parse_args(argv)
                self.assertEqual(ctx.exception.code, 2)
    def test_abbreviated_refused(self):
        argv = ['--sourc', 'a']
        with self.assertRaises(SystemExit) as ctx:
            make_parser().parse_args(argv)
        self.assertEqual(ctx.exception.code, 2)
    def test_exact_options_parse(self):
        args = make_parser().parse_args(['--source', 'a'])
        self.assertEqual(args.source, "a")
    def test_runner_wires_action_and_no_abbrev(self):
        source = RUNNER.read_text(encoding="utf-8")
        self.assertIn("allow_abbrev=False", source)
        self.assertIn('"--source", action=_SingleValueAction', source)

if __name__ == "__main__":
    unittest.main()
