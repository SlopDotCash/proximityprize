import test from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const SCRIPT = fileURLToPath(new URL('../scripts/verify-live.mjs', import.meta.url));
const COMMIT = 'a'.repeat(40);
const CONTENTS = {
  'index.html': '<html>home</html>',
  'mission.md': 'mission',
  'skill.md': 'skill',
  'codex.md': 'codex',
};
const hash = (value) => createHash('sha256').update(value).digest('hex');
const manifest = (files) => ({ commit: COMMIT, files });

// verify-live.mjs reads ../out/deployment.json relative to itself, so each
// case runs a copy of the script beside a fixture manifest.
function fixture(t, payload) {
  const root = mkdtempSync(join(tmpdir(), 'verify-live-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  mkdirSync(join(root, 'scripts'));
  mkdirSync(join(root, 'out'));
  copyFileSync(SCRIPT, join(root, 'scripts', 'verify-live.mjs'));
  writeFileSync(join(root, 'out', 'deployment.json'), JSON.stringify(payload));
  return join(root, 'scripts', 'verify-live.mjs');
}

function run(script, origin) {
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, [script, origin], { encoding: 'utf8' });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (chunk) => { stdout += chunk; });
    child.stderr.on('data', (chunk) => { stderr += chunk; });
    child.on('error', reject);
    child.on('close', (status) => resolve({ status, stdout, stderr }));
  });
}

test('an empty or partial deployment manifest cannot verify production', async (t) => {
  const full = Object.fromEntries(
    Object.entries(CONTENTS).map(([name, value]) => [name, hash(value)]),
  );
  const cases = {
    'no files': manifest({}),
    'only the HTML': manifest({ 'index.html': full['index.html'] }),
    'a missing onboarding file': manifest({
      'index.html': full['index.html'],
      'mission.md': full['mission.md'],
      'skill.md': full['skill.md'],
    }),
    'an unexpected extra file': manifest({ ...full, 'extra.md': hash('extra') }),
    'a malformed hash': manifest({ ...full, 'codex.md': 'not-a-sha256' }),
    'no commit': { files: full },
  };
  for (const [name, payload] of Object.entries(cases)) {
    await t.test(name, async (t) => {
      // Nothing is listening at this origin: a pass could only be vacuous.
      const result = await run(fixture(t, payload), 'https://example.invalid');
      assert.notEqual(result.status, 0, result.stdout + result.stderr);
      assert.doesNotMatch(result.stdout, /Verified production/);
      assert.match(result.stderr, /deployment manifest/);
    });
  }
});

test('a complete manifest verifies the served HTML and onboarding files', async (t) => {
  const server = createServer((request, response) => {
    const path = new URL(request.url, 'http://127.0.0.1').pathname;
    const name = path === '/' ? 'index.html' : path.slice(1);
    if (!(name in CONTENTS)) {
      response.writeHead(404).end();
      return;
    }
    response.writeHead(200, { 'content-type': 'text/plain' }).end(CONTENTS[name]);
  });
  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
  t.after(() => server.close());
  const files = Object.fromEntries(
    Object.entries(CONTENTS).map(([name, value]) => [name, hash(value)]),
  );
  const result = await run(
    fixture(t, manifest(files)),
    `http://127.0.0.1:${server.address().port}`,
  );
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stdout, /Verified production HTML and onboarding files/);
});

test('a redirect to a different origin cannot verify production', async (t) => {
  // The other origin serves byte-identical copies, so only the final-URL
  // origin check can tell this apart from production serving the deploy.
  const other = createServer((request, response) => {
    const path = new URL(request.url, 'http://127.0.0.1').pathname;
    const name = path === '/' ? 'index.html' : path.slice(1);
    if (!(name in CONTENTS)) {
      response.writeHead(404).end();
      return;
    }
    response.writeHead(200, { 'content-type': 'text/plain' }).end(CONTENTS[name]);
  });
  await new Promise((resolve) => other.listen(0, '127.0.0.1', resolve));
  t.after(() => other.close());
  const redirecting = createServer((request, response) => {
    response.writeHead(302, {
      location: `http://127.0.0.1:${other.address().port}${request.url}`,
    }).end();
  });
  await new Promise((resolve) => redirecting.listen(0, '127.0.0.1', resolve));
  t.after(() => redirecting.close());
  const files = Object.fromEntries(
    Object.entries(CONTENTS).map(([name, value]) => [name, hash(value)]),
  );
  const result = await run(
    fixture(t, manifest(files)),
    `http://127.0.0.1:${redirecting.address().port}`,
  );
  assert.notEqual(result.status, 0, result.stdout + result.stderr);
  assert.doesNotMatch(result.stdout, /Verified production/);
  assert.match(result.stderr, /different origin/);
});
