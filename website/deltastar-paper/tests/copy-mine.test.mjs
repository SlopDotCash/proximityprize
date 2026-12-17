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
  return { root, pub, run: (args = []) => spawnSync(process.execPath, [join(scripts, 'copy-mine.mjs'), ...args], { encoding: 'utf8' }) };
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

// A missing onboarding source must not half-publish: every published copy is
// left untouched unless all sources can be read.
const onboardingSources = sources.map(([rel]) => rel);
const destinations = ['mission.md', 'skill.md', 'codex.md'];

function fixture(t, present) {
  const root = mkdtempSync(join(tmpdir(), 'copy-mine-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const staged = join(root, 'website/deltastar-paper/scripts/copy-mine.mjs');
  mkdirSync(dirname(staged), { recursive: true });
  copyFileSync(script, staged);
  const pub = join(root, 'website/deltastar-paper/public');
  mkdirSync(pub, { recursive: true });
  destinations.forEach((name) => writeFileSync(join(pub, name), `old ${name}\n`));
  onboardingSources.forEach((source, index) => {
    if (!present[index]) return;
    const path = join(root, source);
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, `new ${destinations[index]}\n`);
  });
  return { root, staged, pub };
}

test('a missing onboarding source leaves every published copy untouched', (t) => {
  const { staged, pub } = fixture(t, [true, false, true]);
  const result = spawnSync(process.execPath, [staged], { encoding: 'utf8' });
  assert.notEqual(result.status, 0);
  for (const name of destinations) {
    assert.equal(readFileSync(join(pub, name), 'utf8'), `old ${name}\n`);
  }
});

test('all onboarding sources are published together', (t) => {
  const { staged, pub } = fixture(t, [true, true, true]);
  const result = spawnSync(process.execPath, [staged], { encoding: 'utf8' });
  assert.equal(result.status, 0, result.stderr);
  for (const name of destinations) {
    assert.equal(readFileSync(join(pub, name), 'utf8'), `new ${name}\n`);
  }
});

test('refuses arguments instead of publishing anyway', (t) => {
  const { pub, run } = layout(t);
  for (const args of [['--dry-run'], ['--help'], ['mission.md']]) {
    const result = run(args);
    assert.notEqual(result.status, 0, result.stdout);
    assert.match(result.stderr, /expected no arguments/);
    assert.equal(existsSync(join(pub, 'mission.md')), false);
    assert.equal(existsSync(join(pub, 'skill.md')), false);
    assert.equal(existsSync(join(pub, 'codex.md')), false);
  }
});
