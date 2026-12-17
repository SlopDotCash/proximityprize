"""Shell-format values must survive being sourced by a shell.

The shell format emits bare ``name=value`` assignments, but a value is
not always a bare shell word: an ordinary bibliography URL with a
query string (``https://example.com/paper?a=1&b=2``) contains ``&``,
so sourcing the output backgrounds the assignment (losing
``external_refs``) and runs ``b=2`` as a separate command. A value
carrying ``$(...)`` or backticks would execute outright. Quote each
joined value with ``shlex.quote`` so the assignment round-trips;
plain values stay unquoted exactly as before.
"""
import contextlib
import io
import shlex
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


def shell_lines(keys, repo_refs, external_refs):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        review_context.emit_shell(keys, repo_refs, external_refs)
    return buf.getvalue().splitlines()


class ShellQuotingTests(unittest.TestCase):
    def test_query_string_url_is_quoted(self):
        lines = shell_lines(
            ["K"], [], ["https://example.com/paper?a=1&b=2"])
        self.assertEqual(
            lines[2],
            "external_refs='https://example.com/paper?a=1&b=2'")

    def test_command_substitution_is_quoted(self):
        lines = shell_lines(["$(id)"], [], [])
        self.assertEqual(lines[0], "keys='$(id)'")

    def test_plain_and_empty_values_unchanged(self):
        lines = shell_lines(
            ["Smith2020"], ["docs/kb/papers/Smith2020.md"],
            ["https://example.com/paper"])
        self.assertEqual(lines, [
            "keys=Smith2020",
            "repo_context_refs=docs/kb/papers/Smith2020.md",
            "external_refs=https://example.com/paper",
        ])
        self.assertEqual(shell_lines([], [], []), [
            "keys=", "repo_context_refs=", "external_refs="])

    def test_single_quote_value_round_trips(self):
        url = "https://example.com/it's"
        lines = shell_lines(["K"], [], [url])
        self.assertEqual(
            shlex.split(lines[2]), [f"external_refs={url}"])


if __name__ == "__main__":
    unittest.main()
