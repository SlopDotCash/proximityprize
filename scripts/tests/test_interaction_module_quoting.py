#!/usr/bin/env python3
"""Interaction acceptance must quote non-identifier module components.

The workflow turned paths into module names with `sed 's,/,.,g'`, so a file
like `ArkLib/Interactive/my-module.lean` became the invalid target
`ArkLib.Interactive.my-module` (likewise digit-leading, keyword, spaced, or
dotted stems) and `lake build` failed on a module that exists. Non-ASCII
names were also mangled by git's default path quoting (no `-z`).
"""
import os
import shutil
import subprocess
import tempfile
import textwrap
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
WORKFLOW = REPO / ".github" / "workflows" / "interaction.yml"


def compile_step() -> str:
    lines = WORKFLOW.read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines)
                 if line.strip() == "- name: Compile production and acceptance modules")
    run = next(i for i in range(start, len(lines)) if lines[i].strip() == "run: |")
    indent = len(lines[run]) - len(lines[run].lstrip())
    body = []
    for line in lines[run + 1:]:
        if line.strip() and len(line) - len(line.lstrip()) <= indent:
            break
        body.append(line)
    return textwrap.dedent("\n".join(body)) + "\n"


@unittest.skipUnless(shutil.which("bash") and shutil.which("git"),
                     "bash and git are required")
class InteractionModuleQuotingTests(unittest.TestCase):
    def test_non_identifier_components_are_quoted(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            names = ["Plain.lean", "my-module.lean", "123Foo.lean",
                     "theorem.lean", "with space.lean", "Foo.Bar.lean",
                     "Café.lean"]
            for name in names:
                path = root / "ArkLib" / "Interactive" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            scopes = ["Extensions/Interaction", "Extensions/Interactive",
                      "Tests/Interactive", "ProofSystem/Sumcheck",
                      "Extensions/ProofSystem/Batching", "Extensions/ProofSystem/Sumcheck",
                      "Tests/ProofSystem/Batching", "Tests/ProofSystem/Sumcheck"]
            triggers = WORKFLOW.read_text(encoding="utf-8").split("permissions:", 1)[0]
            for scope in scopes:
                self.assertIn(f"- 'ArkLib/{scope}/**'", triggers)
                path = root / "ArkLib" / scope / "Nested" / "Test.lean"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("example : True := trivial\n", encoding="utf-8")
            subprocess.run(["git", "init", "-q", "."], cwd=root, check=True)
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            bin_dir = root / "bin"
            bin_dir.mkdir()
            lake = bin_dir / "lake"
            lake.write_text("#!/bin/sh\nprintf '%s\\n' \"$@\" > \"$LAKE_ARGS\"\n",
                            encoding="utf-8")
            lake.chmod(0o755)
            args_file = root / "lake-args.txt"
            env = {**os.environ,
                   "PATH": f"{bin_dir}:{os.environ['PATH']}",
                   "RUNNER_TEMP": tmp, "LAKE_ARGS": str(args_file)}
            result = subprocess.run(["bash", "-c", compile_step()], cwd=root,
                                    env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            built = args_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(built[0], "build")
            self.assertEqual(set(built[1:]), {
                *("ArkLib." + s.replace("/", ".") + ".Nested.Test" for s in scopes),
                "ArkLib.Interactive.Plain",
                "ArkLib.Interactive.«my-module»",
                "ArkLib.Interactive.«123Foo»",
                "ArkLib.Interactive.«theorem»",
                "ArkLib.Interactive.«with space»",
                "ArkLib.Interactive.«Foo.Bar»",
                "ArkLib.Interactive.«Café»",
            })


if __name__ == "__main__":
    unittest.main()
