"""The angle workflow scripts must not send agents to a personal checkout.

all-open-angles.js, growthlaw-attack.js and bblind-decisive.js hardcoded
``REPO='/Users/shawwalters/.../ArkLib'`` and interpolated it into every
agent prompt as ``TOOLS (cd /Users/shawwalters/...)``, a path that exists
on no other machine.  The prompts must refer to this repository checkout
instead.  Each script is executed under a stub harness (as in
test_growthlaw_attack.py) and every prompt it hands to an agent is checked.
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
const prompts = [];
const phase = () => {};
const log = () => {};
const parallel = async (thunks) => Promise.all(thunks.map((thunk) => thunk()));
const agent = async (prompt, opts) => {
  prompts.push(prompt);
  if (opts.label === 'synthesis') return prompt;
  return {angle: opts.label, headline: 'headline-' + opts.label,
          result: 'inconclusive', evidence: 'evidence',
          honest_gap: 'gap', deltastar_verdict: 'verdict',
          decay_law: 'decay', decisive_verdict: 'verdict',
          claim: 'claim-' + opts.label, holds: true, why: 'why'};
};
async function main() {
__SOURCE__
}
main().then(
  () => console.log(JSON.stringify(prompts)),
  (error) => { console.error(String(error)); process.exit(1); });
"""


@unittest.skipUnless(NODE, "node is required to exercise the workflow scripts")
class AngleScriptPrompts(unittest.TestCase):
    def prompts_for(self, name):
        source = (SCRIPTS / name).read_text(encoding="utf-8")
        self.assertIn("export const meta", source)
        source = source.replace("export const meta", "const meta", 1)
        with tempfile.TemporaryDirectory() as directory:
            harness = Path(directory) / "harness.js"
            harness.write_text(HARNESS.replace("__SOURCE__", source),
                               encoding="utf-8")
            result = subprocess.run([NODE, str(harness)],
                                    capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return json.loads(result.stdout)

    def test_no_prompt_names_a_personal_checkout_path(self):
        for name in ("all-open-angles.js", "growthlaw-attack.js",
                     "bblind-decisive.js"):
            with self.subTest(script=name):
                prompts = self.prompts_for(name)
                self.assertGreater(len(prompts), 1)
                for prompt in prompts:
                    self.assertNotIn("/Users/", prompt)
                self.assertTrue(
                    any("in this repository checkout" in p for p in prompts))


if __name__ == "__main__":
    unittest.main()
