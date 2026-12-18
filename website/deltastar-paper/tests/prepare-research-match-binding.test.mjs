import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import {
  copyFileSync, existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

// Match patterns and except handlers bind a name without an assignment
// store. The literal registry reader ignored both, so a registry that
// rebound RECORDS with `case RECORDS:` (or deleted it with
// `except ... as RECORDS:`) still published the earlier rows, stamped
// with a HEAD whose registry no longer holds them.
function prepareWith(rebinding) {
  const root = mkdtempSync(join(tmpdir(), 'prepare-research-binding-'));
  try {
    const site = join(root, 'website', 'deltastar-paper');
    const scripts = join(site, 'scripts');
    const probes = join(root, 'scripts', 'probes');
    mkdirSync(scripts, { recursive: true });
    mkdirSync(probes, { recursive: true });
    copyFileSync(
      fileURLToPath(new URL('../scripts/prepare-research.py', import.meta.url)),
      join(scripts, 'prepare-research.py'),
    );
    writeFileSync(join(probes, 'hdd_certificates.py'), [
      'NEXP = 18',
      'RECORDS = [(2, 1, 1, 0, 0, 1000), (4, 1, 1, 0, 0, 2000),' +
        ' (8, 1, 1, 0, 0, 3000), (16, 1, 1, 0, 0, 4000)]',
      'RECORDS_LOOSE = []',
      rebinding,
      '',
    ].join('\n'));
    const env = { ...process.env, GIT_CONFIG_NOSYSTEM: '1', HOME: root };
    const git = (...args) => {
      const result = spawnSync('git', args, { cwd: root, env, encoding: 'utf8' });
      assert.equal(result.status, 0, result.stderr);
    };
    git('init', '-q', '-b', 'main');
    git('add', '.');
    git('-c', 'user.name=Test', '-c', 'user.email=test@example.com',
        'commit', '-qm', 'fixture');
    const result = spawnSync(
      'python3', [join(scripts, 'prepare-research.py')],
      { cwd: root, env, encoding: 'utf8' },
    );
    return { result, published: existsSync(join(site, 'data', 'research.json')) };
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test('prepare-research refuses match-pattern registry rebinding', () => {
  for (const rebinding of [
    'match [(2, 1, 1, 0, 0, 1)]:\n    case RECORDS:\n        pass',
    'match RECORDS:\n    case [_, *RECORDS]:\n        pass',
    'match {"rows": []}:\n    case {**RECORDS}:\n        pass',
  ]) {
    const { result, published } = prepareWith(rebinding);
    assert.notEqual(result.status, 0, result.stdout + result.stderr);
    assert.match(result.stdout + result.stderr, /registry mutation/);
    assert.equal(published, false);
  }
});

test('prepare-research refuses except-handler registry rebinding', () => {
  const { result, published } = prepareWith(
    'try:\n    raise ValueError\nexcept ValueError as RECORDS:\n    pass');
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stdout + result.stderr, /registry mutation/);
  assert.equal(published, false);
});
