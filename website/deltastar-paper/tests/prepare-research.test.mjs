import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import {
  copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync,
  rmSync, symlinkSync, writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

// prepare-research.py stamps the rows it reads from the working-tree
// registry with HEAD as sourceCommit, so a dirty registry would publish
// numbers under a commit that does not contain them.
test('prepare-research refuses an uncommitted certificate registry', () => {
  const root = mkdtempSync(join(tmpdir(), 'prepare-research-test-'));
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
    const registry = join(probes, 'hdd_certificates.py');
    const writeRegistry = (agreement) => writeFileSync(registry, [
      'NEXP = 18',
      `RECORDS = [(2, 1, 1, 0, 0, ${agreement}), (4, 1, 1, 0, 0, 2000),` +
        ' (8, 1, 1, 0, 0, 3000), (16, 1, 1, 0, 0, 4000)]',
      'RECORDS_LOOSE = []',
      '',
    ].join('\n'));
    writeRegistry(1000);

    const env = { ...process.env, GIT_CONFIG_NOSYSTEM: '1', HOME: root };
    const git = (...args) => {
      const result = spawnSync('git', args, { cwd: root, env, encoding: 'utf8' });
      assert.equal(result.status, 0, result.stderr);
      return result.stdout.trim();
    };
    git('init', '-q', '-b', 'main');
    git('add', '.');
    git('-c', 'user.name=Test', '-c', 'user.email=test@example.com',
        'commit', '-qm', 'fixture');
    const head = git('rev-parse', 'HEAD');

    const prepare = () => spawnSync(
      'python3', [join(scripts, 'prepare-research.py')],
      { cwd: root, env, encoding: 'utf8' },
    );
    const researchJson = join(site, 'data', 'research.json');

    const clean = prepare();
    assert.equal(clean.status, 0, clean.stderr);
    assert.equal(
      JSON.parse(readFileSync(researchJson, 'utf8')).sourceCommit, head);

    // An uncommitted registry edit must not be published under HEAD.
    writeRegistry(1001);
    rmSync(researchJson);
    const dirty = prepare();
    assert.notEqual(dirty.status, 0, dirty.stdout + dirty.stderr);
    assert.match(dirty.stdout + dirty.stderr, /sourceCommit/);
    assert.equal(existsSync(researchJson), false);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

// A committed symlink at the registry path stays tracked and clean while
// its target changes, so the dirty check cannot see the rows move: the
// target's numbers would be published stamped with a HEAD that contains
// only the link.
test('prepare-research refuses a symlinked certificate registry', () => {
  const root = mkdtempSync(join(tmpdir(), 'prepare-research-test-'));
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
    const outside = join(root, 'outside-registry.py');
    writeFileSync(outside, [
      'NEXP = 18',
      'RECORDS = [(2, 1, 1, 0, 0, 1000), (4, 1, 1, 0, 0, 2000),' +
        ' (8, 1, 1, 0, 0, 3000), (16, 1, 1, 0, 0, 4000)]',
      'RECORDS_LOOSE = []',
      '',
    ].join('\n'));
    symlinkSync(outside, join(probes, 'hdd_certificates.py'));

    const env = { ...process.env, GIT_CONFIG_NOSYSTEM: '1', HOME: root };
    const git = (...args) => {
      const result = spawnSync('git', args, { cwd: root, env, encoding: 'utf8' });
      assert.equal(result.status, 0, result.stderr);
      return result.stdout.trim();
    };
    git('init', '-q', '-b', 'main');
    // Commit the link (and the script), not the target it points at.
    git('add', 'website', 'scripts/probes/hdd_certificates.py');
    git('-c', 'user.name=Test', '-c', 'user.email=test@example.com',
        'commit', '-qm', 'fixture');

    const result = spawnSync(
      'python3', [join(scripts, 'prepare-research.py')],
      { cwd: root, env, encoding: 'utf8' },
    );
    assert.notEqual(result.status, 0, result.stdout + result.stderr);
    assert.match(result.stdout + result.stderr, /symlink/);
    assert.equal(existsSync(join(site, 'data', 'research.json')), false);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
