import test from 'node:test';
import assert from 'node:assert/strict';
import { DOMAIN, encode, ORIGINAL, example } from '../lib/rs-example.ts';

// Independently reproduced in Python using sum(a_i*x**i) mod 17 over all 17**4 polynomials.
test('exact finite-field example and exhaustive list counts', () => {
  assert.deepEqual(ORIGINAL, [7, 8, 2, 7, 1, 1, 11, 5]);
  assert.deepEqual(encode([0, 0, 0, 0]), Array(8).fill(0));
  for (const [errors, expected] of [1, 1, 1, 4, 54].entries()) {
    const result = example(errors);
    assert.equal(result.count, expected);
    assert.equal(result.received.filter((v, i) => v !== ORIGINAL[i]).length, errors);
    for (const word of result.samples) {
      assert.ok(word.filter((v, i) => v !== result.received[i]).length <= errors);
    }
  }
  for (const invalid of [-1, 1.5, 5, NaN]) assert.throws(() => example(invalid), RangeError);
});

test('encode reduces every coefficient into F_17', () => {
  // -1 and 16 are the same field element, so they must encode identically,
  // and every emitted symbol must be a canonical representative 0..16.
  assert.deepEqual(encode([-1, 0, 0, 0]), encode([16, 0, 0, 0]));
  assert.deepEqual(encode([0, -1, 0, 0]), encode([0, 16, 0, 0]));
  assert.deepEqual(encode([18, -34, 51, -1]), encode([1, 0, 0, 16]));
  for (const coefficients of [[-1, -2, -3, -4], [100, -100, 1000, -1000]]) {
    for (const symbol of encode(coefficients)) {
      assert.ok(Number.isInteger(symbol) && symbol >= 0 && symbol < 17, symbol);
    }
  }
  for (const invalid of [[1.5, 0, 0, 0], [NaN, 0, 0, 0], [Infinity, 0, 0, 0]]) {
    assert.throws(() => encode(invalid), RangeError);
  }
});

test('Horner evaluation agrees with exact integer arithmetic near 2^53', () => {
  const big = Number.MAX_SAFE_INTEGER;
  for (const coefficients of [[1, big, 2, 3], [-big, 5], [big, big, big, big], [big - 1, -big, 2]]) {
    const expected = DOMAIN.map((x) => {
      const y = coefficients.reduce((sum, a, i) => sum + BigInt(a) * BigInt(x) ** BigInt(i), 0n);
      return Number(((y % 17n) + 17n) % 17n);
    });
    assert.deepEqual(encode(coefficients), expected);
  }
});

test('encode refuses a sparse or wrong-length coefficient list', () => {
  // Holes are skipped by some/map/reduceRight: without the length
  // and per-index check these encode as the zero polynomial (or a
  // shorter message) instead of being refused.
  for (const coefficients of [[], [1, 2, 3], [1, 2, 3, 4, 5],
                              [, , ,], [1, , 3, 4]]) {
    assert.throws(() => encode(coefficients), RangeError);
  }
});
