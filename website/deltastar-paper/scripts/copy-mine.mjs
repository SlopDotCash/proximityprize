// Publishes the canonical agent onboarding files from docs/contributing/agent-workflows to the
// site's public/ dir so they're served at the domain root:
//   proximityprize.pages.dev/mission.md   (the always-latest mission)
//   proximityprize.pages.dev/skill.md     (Claude Code skill bootstrap)
//   proximityprize.pages.dev/codex.md     (Codex bootstrap)
// Runs automatically before `dev` and `build` (npm pre* hooks). Generated files
// are committed; /docs/contributing/agent-workflows/* stays the only edited copy.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { dirname, resolve } from "node:path";

const here = dirname(fileURLToPath(import.meta.url));
const repoRoot = resolve(here, "../../.."); // website/deltastar-paper/scripts -> repo root
const pub = resolve(here, "..", "public");

const files = [
  ["docs/contributing/agent-workflows/MISSION.md", "mission.md"],
  ["docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md", "skill.md"],
  ["docs/contributing/agent-workflows/codex/AGENTS.md", "codex.md"],
];

// Read every source before publishing any of them: a missing or unreadable
// onboarding file must not leave public/ holding a mix of old and new copies.
const contents = files.map(([src]) => readFileSync(resolve(repoRoot, src)));
mkdirSync(pub, { recursive: true });
files.forEach(([src, dst], index) => {
  writeFileSync(resolve(pub, dst), contents[index]);
  console.log(`copy-mine: ${src} -> public/${dst}`);
});
