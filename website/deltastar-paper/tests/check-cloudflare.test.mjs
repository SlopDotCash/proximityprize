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

test('a malformed account id or token is refused before any request', () => {
  // The account id goes into the request URL path: punctuation in it
  // retargets the check at a different path instead of failing as bad
  // configuration. Each value must be refused by name, with no fetch.
  for (const account of ['a/b', 'a?x=1', 'a#frag', 'a b', '../other']) {
    const result = run({
      CLOUDFLARE_API_TOKEN: 'dummy',
      CLOUDFLARE_ACCOUNT_ID: account,
    });
    assert.notEqual(result.status, 0, account);
    assert.match(result.stderr, /CLOUDFLARE_ACCOUNT_ID must be a single account id/);
  }
  const spaced = run({
    CLOUDFLARE_API_TOKEN: 'two tokens',
    CLOUDFLARE_ACCOUNT_ID: 'abc123',
  });
  assert.notEqual(spaced.status, 0);
  assert.match(spaced.stderr, /CLOUDFLARE_API_TOKEN a single token/);
});
