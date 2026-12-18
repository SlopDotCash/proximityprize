"""update-lib.sh regenerates its own checkout, not the caller's.

The wrapper cd-ed to `git rev-parse --show-toplevel` in the caller's cwd,
so invoking it from another repository ran that repository's
update-library-surfaces.py (or failed outside a repository).
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]


class UpdateLibOwnCheckout(unittest.TestCase):
    def test_invoked_from_another_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            own = root / "own"
            (own / "scripts").mkdir(parents=True)
            shutil.copy2(SCRIPTS / "update-lib.sh", own / "scripts" / "update-lib.sh")
            (own / "scripts" / "update-library-surfaces.py").write_text(
                "from pathlib import Path\nPath('own-marker').write_text('own')\n"
            )
            caller = root / "caller"
            (caller / "scripts").mkdir(parents=True)
            subprocess.run(["git", "init", "-q"], cwd=caller, check=True)
            (caller / "scripts" / "update-library-surfaces.py").write_text(
                "from pathlib import Path\nPath('caller-marker').write_text('caller')\n"
            )
            link = caller / "update-lib.sh"
            link.symlink_to(own / "scripts" / "update-lib.sh")
            result = subprocess.run(
                ["bash", str(link)], cwd=caller, capture_output=True, text=True
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertTrue((own / "own-marker").exists())
            self.assertFalse((caller / "caller-marker").exists())


if __name__ == "__main__":
    unittest.main()
