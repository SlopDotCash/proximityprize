"""The declaration audit must not write its report over a tracked file.

The output guard only refused `.lean` targets and paths inside
`ArkLib/`, so `--output lakefile.toml` (or this script itself, or a
tracked JSON manifest) passed validation and the JSON report
overwrote the tracked file after the audit ran. Every tracked
in-repo target is now refused before auditing, except the documented
snapshot `scripts/integration/public-declaration-audit.json` that
the audit exists to refresh.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/integration/audit_public_declarations.py"


class AuditPublicDeclarationsTrackedOutput(unittest.TestCase):
    def test_tracked_output_refused(self):
        targets = [
            ROOT / "lakefile.toml",
            ROOT / "scripts/integration/audit_public_declarations.py",
            ROOT / "scripts/integration/downstream-extensions.json",
        ]
        for target in targets:
            with self.subTest(target=target):
                before = target.read_bytes()
                result = subprocess.run(
                    [sys.executable, str(PROBE), "--output", str(target)],
                    capture_output=True, text=True, timeout=60, cwd=ROOT,
                )
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn("Traceback", result.stderr)
                self.assertIn("--output", result.stderr)
                self.assertEqual(target.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
