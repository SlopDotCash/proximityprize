import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const script = fileURLToPath(new URL('../scripts/copy-mine.mjs', import.meta.url));
const sources = [
  'docs/contributing/agent-workflows/MISSION.md',
  'docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md',
  'docs/contributing/agent-workflows/codex/AGENTS.md',
];
const destinations = ['mission.md', 'skill.md', 'codex.md'];

function fixture(present) {
  const root = mkdtempSync(join(tmpdir(), 'copy-mine-'));
  const staged = join(root, 'website/deltastar-paper/scripts/copy-mine.mjs');
  mkdirSync(dirname(staged), { recursive: true });
  copyFileSync(script, staged);
  const pub = join(root, 'website/deltastar-paper/public');
  mkdirSync(pub, { recursive: true });
  destinations.forEach((name) => writeFileSync(join(pub, name), `old ${name}\n`));
  sources.forEach((source, index) => {
    if (!present[index]) return;
    const path = join(root, source);
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, `new ${destinations[index]}\n`);
  });
  return { root, staged, pub };
}

test('a missing onboarding source leaves every published copy untouched', () => {
  const { staged, pub } = fixture([true, false, true]);
  const result = spawnSync(process.execPath, [staged], { encoding: 'utf8' });
  assert.notEqual(result.status, 0);
  for (const name of destinations) {
    assert.equal(readFileSync(join(pub, name), 'utf8'), `old ${name}\n`);
  }
});

test('all onboarding sources are published together', () => {
  const { staged, pub } = fixture([true, true, true]);
  const result = spawnSync(process.execPath, [staged], { encoding: 'utf8' });
  assert.equal(result.status, 0, result.stderr);
  for (const name of destinations) {
    assert.equal(readFileSync(join(pub, name), 'utf8'), `new ${name}\n`);
  }
});
