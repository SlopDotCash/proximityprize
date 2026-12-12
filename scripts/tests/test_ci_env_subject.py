#!/usr/bin/env python3
"""A commit subject of exactly `EOF` must not break the CI env file.

The timing-paths step wrote the subject into $GITHUB_ENV as a heredoc with
the fixed delimiter EOF. A subject line reading `EOF` terminated the value
early and left a stray `EOF` line, which the runner rejects as an invalid
env-file entry -- failing CI for a legal commit subject.
"""
import os
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
WORKFLOW = REPO / ".github" / "workflows" / "ci.yml"


def timing_paths_step() -> str:
    lines = WORKFLOW.read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines)
                 if line.strip() == "- name: Initialize timing paths")
    run = next(i for i in range(start, len(lines)) if lines[i].strip() == "run: |")
    indent = len(lines[run]) - len(lines[run].lstrip())
    body = []
    for line in lines[run + 1:]:
        if line.strip() and len(line) - len(line.lstrip()) <= indent:
            break
        body.append(line)
    return textwrap.dedent("\n".join(body)) + "\n"


def parse_env_file(text: str) -> dict:
    """Parse $GITHUB_ENV the way the runner does (name=value and heredocs)."""
    env = {}
    lines = text.splitlines()
    index = 0
    while index < len(lines):
        line = lines[index]
        heredoc = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*)<<(.+)", line)
        if heredoc:
            name, delimiter = heredoc.groups()
            values = []
            index += 1
            while index < len(lines) and lines[index] != delimiter:
                values.append(lines[index])
                index += 1
            if index >= len(lines):
                raise AssertionError(f"unterminated heredoc for {name}")
            env[name] = "\n".join(values)
        elif "=" in line:
            name, value = line.split("=", 1)
            env[name] = value
        elif line:
            raise AssertionError(f"invalid env-file line: {line!r}")
        index += 1
    return env


@unittest.skipUnless(shutil.which("bash") and shutil.which("git"),
                     "bash and git are required")
class CiEnvSubjectTests(unittest.TestCase):
    def run_step(self, subject: str) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            git = ["git", "-C", tmp, "-c", "user.name=t",
                   "-c", "user.email=t@example.invalid"]
            subprocess.run(["git", "init", "-q", tmp], check=True)
            subprocess.run([*git, "commit", "-q", "--allow-empty",
                            "-m", subject], check=True)
            env_file = root / "github-env"
            env = {**os.environ, "RUNNER_TEMP": tmp,
                   "SOURCE_SHA": "0" * 40, "SOURCE_BRANCH": "feature",
                   "GITHUB_ENV": str(env_file)}
            result = subprocess.run(["bash", "-eo", "pipefail", "-c",
                                     timing_paths_step()],
                                    cwd=root, env=env,
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return parse_env_file(env_file.read_text(encoding="utf-8"))

    def test_eof_subject_round_trips(self):
        env = self.run_step("EOF")
        self.assertEqual(env["BUILD_TIMING_SOURCE_SUBJECT"], "EOF")
        self.assertEqual(env["BUILD_TIMING_SOURCE_BRANCH"], "feature")

    def test_subject_with_equals_round_trips(self):
        env = self.run_step("fix: a=b and c=d")
        self.assertEqual(env["BUILD_TIMING_SOURCE_SUBJECT"], "fix: a=b and c=d")


if __name__ == "__main__":
    unittest.main()
