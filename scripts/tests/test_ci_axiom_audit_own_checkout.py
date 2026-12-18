"""ci-axiom-audit.sh must audit its own checkout, not the caller's.

The wrapper resolved the repository root with
``git rev-parse --show-toplevel`` in the caller's cwd. Invoked by path
(or through a symlink) while standing in another checkout, it therefore
ran that tree's ``scripts/axiom_audit.py`` and reported that tree's
audit result for this one -- the same wrong-checkout trap
``scripts/pg-warm.sh`` already resolves its own directory to avoid.

Each tree gets a stub ``axiom_audit.py`` that prints its working
directory, so the printed directory is the checkout that was audited.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

BASH = shutil.which("bash")
SCRIPT = Path(__file__).resolve().parents[1] / "ci-axiom-audit.sh"


@unittest.skipIf(BASH is None, "bash is required")
class CiAxiomAuditOwnCheckout(unittest.TestCase):
    def make_trees(self, root):
        trees = {}
        for name in ("repo", "other"):
            tree = root / name
            (tree / "scripts").mkdir(parents=True)
            stub = tree / "scripts" / "axiom_audit.py"
            stub.write_text(
                "import os\n"
                f"print({name + ':%s'!r} % os.getcwd())\n",
                encoding="utf-8",
            )
            trees[name] = tree
        shutil.copyfile(SCRIPT, trees["repo"] / "scripts" / "ci-axiom-audit.sh")
        subprocess.run(["git", "init", "-q", str(trees["other"])],
                       check=True)
        return trees["repo"], trees["other"]

    def run_audit(self, script, cwd):
        return subprocess.run(
            [BASH, str(script)], cwd=cwd, env=dict(os.environ),
            capture_output=True, text=True, check=False,
        )

    def test_invoked_by_path_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            result = self.run_audit(
                repo / "scripts" / "ci-axiom-audit.sh", other)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn(f"repo:{repo}", result.stdout.splitlines())
            self.assertNotIn(f"other:{other}", result.stdout.splitlines())

    def test_invoked_through_symlink_in_another_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, other = self.make_trees(root)
            link = other / "scripts" / "ci-axiom-audit.sh"
            link.symlink_to(repo / "scripts" / "ci-axiom-audit.sh")
            result = self.run_audit(link, other)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn(f"repo:{repo}", result.stdout.splitlines())
            self.assertNotIn(f"other:{other}", result.stdout.splitlines())


if __name__ == "__main__":
    unittest.main()
