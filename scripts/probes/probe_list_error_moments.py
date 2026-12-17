"""Recover a list from error-set counts, keeping the original grid only.

The exhaustive test uses F_7 and all words modulo adding a line.
No message enumeration is used by the local interpolation or the peeling test.
"""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def check(ok):
    if not ok:
        raise AssertionError("moment or reconstruction mismatch")


def subsets(items, size):
    return map(frozenset, combinations(items, size))


def grid_counts():
    n = 2**30
    # k, t, proposed size of a private test (before the one-site extensions).
    for q, t, m in [(2, 549453858, 3653), (4, 278921216, 6681),
                    (8, 142606336, 9804), (16, 71303168, 21161)]:
        d, e = t - n//q, n-t
        check(256 <= m+1 <= min(d, e))
        check(2**128*(e-d-1)**m < e**m)
        check(2**128*(e-d-1)**(m-1) >= e**(m-1))
        for u in (t, t-1):
            exponent = n if q != 16 else 6*u
            check(q != 16 or 3*n < 64*u)
            check(exponent+1 < 254*(u-n//q))
            check(comb(u+128, 128) < 2**3200)
            if q == 8:
                check(comb(u+128, 128) < 2**(u-n//q-8385855))
        print(f"rate 1/{q}: t={t}, margin={d}, private test size={m}")


def recover(n, moments, r, budget):
    """Use only positive moments and literal conditioning of width at most r."""
    powers = [u for k in range(r+1) for u in subsets(range(n), k)]
    residual = moments.copy()
    out = {}
    while residual[frozenset()]:
        if len(out) >= budget:
            return None
        positive, negative = frozenset(), frozenset()

        def mass(u):
            return sum((-1)**j*residual[positive | a | u]
                       for j in range(len(negative)+1) for a in subsets(negative, j))

        for _ in range(r):
            weight = mass(frozenset())
            marg = [mass(frozenset([i])) for i in range(n)]
            check(all(0 <= m <= weight for m in marg))
            split = next((i for i, m in enumerate(marg) if 0 < m < weight), None)
            if split is None:
                atom = frozenset(i for i, m in enumerate(marg) if m)
                check(atom not in out)
                out[atom] = weight
                for u in powers:
                    if u <= atom:
                        residual[u] -= weight
                        check(residual[u] >= 0)
                break
            # Choosing a side by weight alone need not halve the number of atoms.
            # Exhaust all short conditions instead when the greedy choice stalls.
            if 2*marg[split] <= weight:
                positive |= {split}
            else:
                negative |= {split}
        else:
            found = False
            for cond in powers:
                if len(cond) >= r:
                    continue
                for positive in (a for j in range(len(cond)+1) for a in subsets(cond, j)):
                    negative = cond - positive
                    weight = mass(frozenset())
                    if not weight:
                        continue
                    marg = [mass(frozenset([i])) for i in range(n)]
                    if all(m in (0, weight) for m in marg):
                        atom = frozenset(i for i, m in enumerate(marg) if m)
                        check(atom not in out)
                        out[atom] = weight
                        for u in powers:
                            if u <= atom:
                                residual[u] -= weight
                        found = True
                        break
                if found:
                    break
            if not found:
                return None
    return out


def build_tests(patterns):
    """Return a unimodular system of inclusion tests and its integer inverse."""
    if not patterns:
        return [], lambda values: {}
    if len(patterns) == 1:
        atom, = patterns
        return [frozenset()], lambda values: {atom: values[frozenset()]}
    x = min(set.union(*map(set, patterns)) - set.intersection(*map(set, patterns)))
    zero = {u for u in patterns if x not in u}
    one = {u-{x} for u in patterns if x in u}
    union, decode_union = build_tests(zero | one)
    both, decode_both = build_tests(zero & one)
    tests = union+[a | {x} for a in both]
    check(len(tests) == len(patterns))
    check(all(2**len(a) <= len(patterns) for a in tests))

    def decode(values):
        combined = decode_union(values)
        restricted = {a: values[a | {x}] - sum(combined[u] for u in one-zero if a <= u)
                      for a in both}
        split = decode_both(restricted)
        result = {u: combined[u]-split.get(u, 0) for u in zero}
        result.update({u | {x}: split.get(u, combined[u]) for u in one})
        return result

    return tests, decode


def adaptive(n, read, r, budget):
    """Prefix recovery receives only an oracle for the moments, never the list."""
    mass = read(frozenset())
    prefixes = {frozenset(): mass} if mass else {}
    count = 1
    for x in range(n):
        if len(prefixes) > budget:
            return None
        tests, decode = build_tests(set(prefixes))
        check(all(len(a) < r for a in tests))
        ones = decode({a: read(a | {x}) for a in tests})
        count += len(tests)
        check(count <= 1+n*budget)
        next_prefixes = {}
        for a, w in prefixes.items():
            check(0 <= ones[a] <= w)
            if ones[a]:
                next_prefixes[a | {x}] = ones[a]
            if w > ones[a]:
                next_prefixes[a] = w-ones[a]
        prefixes = next_prefixes
    return prefixes if len(prefixes) <= budget else None


def stress():
    """Equal projections, skewed weights, empty input and support over budget."""
    rng = Random(128)
    for n in range(1, 10):
        for width in range(1, min(6, n+1)):
            for b in (0, 1, 2**width-1, 2**width):
                patterns = {frozenset(j for j in range(n) if mask >> j & 1):
                            rng.randrange(1, 2**80)
                            for mask in rng.sample(range(2**n), b)}
                def read(u):
                    return sum(w for a, w in patterns.items() if u <= a)
                expected = patterns if b < 2**width else None
                check(adaptive(n, read, width, 2**width-1) == expected)
    print("Adaptive recovery passed 80-bit weight tests up to nine sites")


def histogram(grid, word, p, t, r):
    """Enumerate windows and interpolate from pairs, independently of the list."""
    hist = Counter()
    for window in subsets(grid, t+r):
        seen = set()
        for a, b in combinations(window, 2):
            slope = (word[b]-word[a])*pow(b-a, -1, p) % p
            err = frozenset(x for x in window if (word[x]-word[a]-slope*(x-a)) % p)
            if len(err) <= r:
                seen.add(err)
        check(len(seen) <= 1)
        hist.update(seen)
    return hist


def replay(p, n, t, r, words):
    indices = range(n)
    moments = [u for i in range(r+1) for u in subsets(indices, i)]
    sizes = Counter()
    for word in words:
        hist = histogram(indices, word, p, t, r)
        got = {}
        for u in moments:
            numerator = sum(count*comb(t+r-len(v), t)
                            for v, count in hist.items() if u <= v)
            got[u], rem = divmod(numerator, comb(n-t-len(u), r-len(u)))
            check(rem == 0)

        errors = [frozenset(x for x in indices if (a*x+b-word[x]) % p)
                  for a, b in product(range(p), repeat=2)]
        target = {e: comb(n-len(e), t) for e in errors if len(e) <= n-t}
        sizes[len(target)] += 1
        check(all(got[u] == sum(w for e, w in target.items() if u <= e) for u in moments))
        for budget in {1, 2**r-1}:
            result = recover(n, got, r, budget)
            check(result == (target if len(target) <= budget else None))
            check(adaptive(n, got.__getitem__, r, budget) == result)
    print(f"F_{p}, n={n}, t={t}, r={r}: checked {sum(sizes.values())} words",
          sorted(sizes.items()))


def parity():
    for r in range(1, 7):
        def moments(bit):
            err = [a for i in range(bit, r+2, 2) for a in subsets(range(r+1), i)]
            check(len(err) == 2**r)
            return tuple(sum(u <= a for a in err) for k in range(r+1)
                         for u in subsets(range(r+1), k))
        check(moments(0) == moments(1))
    print("Positive support threshold attained on abstract patterns for orders 1 through 6")


if __name__ == "__main__":
    grid_counts()
    parity()
    stress()
    replay(7, 7, 4, 2, ((0, 0)+word for word in product(range(7), repeat=5)))
    rng = Random(436)
    replay(17, 10, 5, 3, (tuple(rng.randrange(17) for _ in range(10)) for _ in range(500)))
