import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const script = fileURLToPath(new URL('../scripts/check-cloudflare.mjs', import.meta.url));

function run(env) {
  return spawnSync(process.execPath, [script], {
    encoding: 'utf8',
    env: { ...process.env, ...env },
  });
}

test('missing-config error names the environment variables the script reads', () => {
  const result = run({
    CLOUDFLARE_API_TOKEN: '',
    CLOUDFLARE_ACCOUNT_ID: '',
    // The Actions secret/variable names are not environment variables: setting
    // them must not be what the error tells a local caller to do.
    PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN: 'dummy',
    PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID: 'dummy',
  });
  assert.notEqual(result.status, 0);
  assert.match(result.stderr, /CLOUDFLARE_API_TOKEN/);
  assert.match(result.stderr, /CLOUDFLARE_ACCOUNT_ID/);
  assert.doesNotMatch(
    result.stderr,
    /Configure PROXIMITYPRIZE_CLOUDFLARE_API_TOKEN and PROXIMITYPRIZE_CLOUDFLARE_ACCOUNT_ID/,
  );
});

test('whitespace-only values count as missing, not as credentials', () => {
  const result = run({
    CLOUDFLARE_API_TOKEN: '  ',
    CLOUDFLARE_ACCOUNT_ID: '\t',
  });
  assert.notEqual(result.status, 0);
  assert.match(result.stderr, /Set CLOUDFLARE_API_TOKEN and CLOUDFLARE_ACCOUNT_ID/);
});

import { mkdtempSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

function runWithFetchStub(stub, env) {
  const dir = mkdtempSync(join(tmpdir(), 'check-cloudflare-'));
  const preload = join(dir, 'stub.mjs');
  writeFileSync(preload, stub);
  return spawnSync(process.execPath, [script], {
    encoding: 'utf8',
    env: {
      ...process.env,
      CLOUDFLARE_API_TOKEN: 'dummy',
      CLOUDFLARE_ACCOUNT_ID: 'dummy',
      ...env,
      NODE_OPTIONS: `--import ${pathToFileURL(preload).href}`,
    },
  });
}

test('a non-JSON API error page is the clean mismatch error, not a SyntaxError', () => {
  const result = runWithFetchStub(
    `globalThis.fetch = async () => new Response('<html>502</html>', { status: 502 });`,
    {},
  );
  assert.notEqual(result.status, 0);
  assert.match(result.stderr, /Cloudflare access or project mismatch/);
  assert.doesNotMatch(result.stderr, /SyntaxError/);
});

test('the account id is encoded as one URL path segment', () => {
  // Interpolated raw, "a/b?x=1" sent the request to a different API path;
  // the stub only confirms the project for the encoded spelling.
  const result = runWithFetchStub(
    `globalThis.fetch = async (url) => String(url).includes('/accounts/a%2Fb%3Fx%3D1/')
       ? Response.json({ success: true, result: { production_branch: 'main', subdomain: 'proximityprize.pages.dev' } })
       : Response.json({ success: false }, { status: 404 });`,
    { CLOUDFLARE_ACCOUNT_ID: 'a/b?x=1' },
  );
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.match(result.stdout, /Confirmed proximityprize\.pages\.dev/);
});
