"""The growth-law workflow must actually run its Consequence phase.

`parallel` takes thunks (as every other call in the workflow scripts does:
`parallel(items.map(a => () => agent(...)))`). The Consequence phase instead
passed the plain item objects to `parallel` and mapped over its result, so
the two consequence agents were never invoked.
"""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
NODE = shutil.which("node")

HARNESS = """
const labels = [];
const phase = () => {};
const log = () => {};
const parallel = async (thunks) => Promise.all(thunks.map((thunk) => thunk()));
const agent = async (prompt, opts) => {
  labels.push(opts.label);
  if (opts.label === 'synthesis') return prompt;
  return {angle: opts.label, headline: 'headline-' + opts.label,
          result: 'inconclusive', evidence: 'evidence',
          decay_law: 'decay', honest_gap: 'gap'};
};
async function main() {
__SOURCE__
}
main().then(
  (result) => console.log(JSON.stringify({labels, synth: result.synth})),
  (error) => { console.error(String(error)); process.exit(1); });
"""


@unittest.skipUnless(NODE, "node is required to exercise the workflow script")
class GrowthlawAttack(unittest.TestCase):
    def test_consequence_agents_run_and_reach_synthesis(self):
        source = (SCRIPTS / "growthlaw-attack.js").read_text(encoding="utf-8")
        self.assertIn("export const meta", source)
        source = source.replace("export const meta", "const meta", 1)
        with tempfile.TemporaryDirectory() as directory:
            harness = Path(directory) / "harness.js"
            harness.write_text(HARNESS.replace("__SOURCE__", source), encoding="utf-8")
            result = subprocess.run([NODE, str(harness)], capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        payload = json.loads(result.stdout)
        self.assertEqual(payload["labels"], [
            "d:decay-curve-measure",
            "d:decay-analytic-derive",
            "d:monomial-worst-check",
            "d:2adic-stall-mechanism",
            "c:window-empty-consequence",
            "c:reconcile-both-comments",
            "synthesis",
        ])
        self.assertIn("headline-c:window-empty-consequence", payload["synth"])
        self.assertIn("headline-c:reconcile-both-comments", payload["synth"])


if __name__ == "__main__":
    unittest.main()
