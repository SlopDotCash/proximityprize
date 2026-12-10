import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import {
  copyFileSync, existsSync, linkSync, mkdirSync, mkdtempSync,
  readFileSync, rmSync, symlinkSync, writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const script = resolve(here, '..', 'scripts', 'copy-mine.mjs');
const sources = [
  ['docs/contributing/agent-workflows/MISSION.md', 'mission\n'],
  ['docs/contributing/agent-workflows/claude/proximity-prize/SKILL.md', 'skill\n'],
  ['docs/contributing/agent-workflows/codex/AGENTS.md', 'codex\n'],
];

// copy-mine resolves every path from its own location, so each case builds a
// miniature repository layout and runs a copy of the script inside it.
function layout(t) {
  const root = mkdtempSync(join(tmpdir(), 'copy-mine-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const scripts = join(root, 'website', 'deltastar-paper', 'scripts');
  mkdirSync(scripts, { recursive: true });
  copyFileSync(script, join(scripts, 'copy-mine.mjs'));
  for (const [rel, text] of sources) {
    const path = join(root, rel);
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, text);
  }
  const pub = join(root, 'website', 'deltastar-paper', 'public');
  mkdirSync(pub, { recursive: true });
  return { root, pub, run: () => spawnSync(process.execPath, [join(scripts, 'copy-mine.mjs')], { encoding: 'utf8' }) };
}

test('publishes the three onboarding files', (t) => {
  const { pub, run } = layout(t);
  const result = run();
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(join(pub, 'mission.md'), 'utf8'), 'mission\n');
  assert.equal(readFileSync(join(pub, 'skill.md'), 'utf8'), 'skill\n');
  assert.equal(readFileSync(join(pub, 'codex.md'), 'utf8'), 'codex\n');
});

test('refuses a symlinked destination instead of overwriting its target', (t) => {
  const { root, pub, run } = layout(t);
  const victim = join(root, 'victim.txt');
  writeFileSync(victim, 'original\n');
  symlinkSync(victim, join(pub, 'mission.md'));
  const result = run();
  assert.notEqual(result.status, 0, result.stdout);
  assert.equal(readFileSync(victim, 'utf8'), 'original\n');
});

test('refuses a hard-linked destination instead of overwriting the other name', (t) => {
  const { root, pub, run } = layout(t);
  const victim = join(root, 'victim.txt');
  writeFileSync(victim, 'original\n');
  linkSync(victim, join(pub, 'mission.md'));
  const result = run();
  assert.notEqual(result.status, 0, result.stdout);
  assert.equal(readFileSync(victim, 'utf8'), 'original\n');
});

test('refuses a symlinked public directory', (t) => {
  const { root, pub, run } = layout(t);
  const elsewhere = join(root, 'elsewhere');
  mkdirSync(elsewhere);
  rmSync(pub, { recursive: true });
  symlinkSync(elsewhere, pub);
  const result = run();
  assert.notEqual(result.status, 0, result.stdout);
  assert.equal(existsSync(join(elsewhere, 'mission.md')), false);
});

test('refuses a symlinked source instead of publishing its target', (t) => {
  const { root, pub, run } = layout(t);
  const outside = join(root, 'outside.txt');
  writeFileSync(outside, 'outside\n');
  const mission = join(root, sources[0][0]);
  rmSync(mission);
  symlinkSync(outside, mission);
  const result = run();
  assert.notEqual(result.status, 0, result.stdout);
  assert.equal(existsSync(join(pub, 'mission.md')), false);
});

test('refuses a symlinked source ancestor directory', (t) => {
  const { root, pub, run } = layout(t);
  const outside = join(root, 'outside-workflows');
  mkdirSync(join(outside, 'claude', 'proximity-prize'), { recursive: true });
  mkdirSync(join(outside, 'codex'), { recursive: true });
  writeFileSync(join(outside, 'MISSION.md'), 'outside mission\n');
  writeFileSync(join(outside, 'claude', 'proximity-prize', 'SKILL.md'), 'outside skill\n');
  writeFileSync(join(outside, 'codex', 'AGENTS.md'), 'outside codex\n');
  const workflows = join(root, 'docs', 'contributing', 'agent-workflows');
  rmSync(workflows, { recursive: true });
  symlinkSync(outside, workflows);
  const result = run();
  assert.notEqual(result.status, 0, result.stdout);
  assert.equal(existsSync(join(pub, 'mission.md')), false);
});

test('validates every destination before publishing any file', (t) => {
  const { root, pub, run } = layout(t);
  const victim = join(root, 'victim.txt');
  writeFileSync(victim, 'original\n');
  symlinkSync(victim, join(pub, 'skill.md'));
  const result = run();
  assert.notEqual(result.status, 0, result.stdout);
  assert.equal(existsSync(join(pub, 'mission.md')), false);
  assert.equal(readFileSync(victim, 'utf8'), 'original\n');
});
