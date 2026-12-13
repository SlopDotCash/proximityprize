import test from 'node:test';
import assert from 'node:assert/strict';
import { encode, ORIGINAL, example } from '../lib/rs-example.ts';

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
  // A coefficient near 2^53 is still an exact integer, but adding it to
  // the Horner accumulator before reducing rounds away its low bits, so
  // it must be reduced first: 2^53 - 1 is 14 in F_17.
  const big = 2 ** 53 - 1;
  assert.deepEqual(encode([1, big, 2, 3]), encode([1, 14, 2, 3]));
  assert.deepEqual(encode([-big, 5, 0, 0]), encode([-14, 5, 0, 0]));
  assert.deepEqual(encode([big, big, big, big]), encode([14, 14, 14, 14]));
  for (const invalid of [[1.5, 0, 0, 0], [NaN, 0, 0, 0], [Infinity, 0, 0, 0]]) {
    assert.throws(() => encode(invalid), RangeError);
  }
});
