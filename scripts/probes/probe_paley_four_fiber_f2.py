#!/usr/bin/env python3
"""Linear-algebra form of the four-fiber binary character test.

For the complete overlap shape of a punctured four-head list on a subgroup H of
order n = 4h in F_p (see docs/research/proximity-gap/four-fiber-quadratic-characters.md),
a marking (a,b,c,d,e,f,z,w) of eight exceptional sites determines two affine
systems over F_2 (one per twist bit) in the unknown colour bits x, y on the
n - 8 ordinary sites and two constants b0, b1.  The census in
scripts/probes/probe_four_fiber_quadratic_characters.py enumerates balanced
partitions; here we solve the systems by Gaussian elimination, so that n can
be large, and then test balance, the quartic test and the exact pencil
equations on the (few) solutions.  Note: docs/research/proximity-gap/paley-four-fiber-descent.md.

Usage:
  probe_paley_four_fiber_f2.py --selftest          solver vs the p = 17 census
  probe_paley_four_fiber_f2.py --families N P      six-tuple census (a = 1) by involution type
  probe_paley_four_fiber_f2.py --sample N P ZW SEED  150 sampled six-tuples, ZW (z,w) each
  probe_paley_four_fiber_f2.py --sample-fast N P ZW SEED  same, six-tuples by rejection sampling
  probe_paley_four_fiber_f2.py --random N P TRIALS SEED  random markings with corank table
  probe_paley_four_fiber_f2.py --census N P WORKERS [SHAPE]  every marking of SHAPE
      (complete | missing | triple) with its first site 1
"""
import random
import sys
from math import prod


def charbit(a, p):
    r = pow(a % p, (p - 1) // 2, p)
    assert r in (1, p - 1), "zero argument"
    return int(r != 1)


def root(sites, x, p):
    return prod((x - s) for s in sites) % p


def solve_f2(rows, ncols):
    """rows: list of (mask, rhs). Return (particular, basis) or None."""
    piv = {}  # pivot column -> (mask, rhs)
    order = []
    for mask, rhs in rows:
        for col in order:
            if mask >> col & 1:
                pm, pr = piv[col]
                mask ^= pm
                rhs ^= pr
        if mask == 0:
            if rhs:
                return None
            continue
        col = (mask & -mask).bit_length() - 1
        # reduce existing pivots
        for c2 in order:
            pm, pr = piv[c2]
            if pm >> col & 1:
                piv[c2] = (pm ^ mask, pr ^ rhs)
        piv[col] = (mask, rhs)
        order.append(col)
    part = 0
    for col, (pm, pr) in piv.items():
        if pr:
            part |= 1 << col
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = 1 << fc
        for col, (pm, pr) in piv.items():
            if pm >> fc & 1:
                v |= 1 << col
        basis.append(v)
    return part, basis


class Marking:
    """shape 'complete': marked (a,b,c,d,e,f,z,w); 'missing': (a,b,c,d,e,z);
    'triple': (c,d,e,t,z).  Conventions of probe_four_fiber_quadratic_characters.py."""

    def __init__(self, p, H, marked, shape="complete"):
        self.p = p
        self.shape = shape
        self.marked = tuple(marked)
        self.H = H
        n = len(H)
        self.n = n
        self.h = n // 4
        if shape == "complete":
            a, b, c, d, e, f, z, w = marked
            extra = ({b}, {d}, {f}, {a}, {c}, {f})
        elif shape == "missing":
            a, b, c, d, e, z = marked
            extra = ({b}, {d}, set(), {a}, {c}, set())
        elif shape == "triple":
            c, d, e, t, z = marked
            extra = (set(), {d}, set(), set(), {c}, set())
        else:
            raise ValueError(shape)
        assert len(set(marked)) == len(marked) and set(marked) <= set(H)
        self.pool = [v for v in H if v not in marked]
        m = len(self.pool)
        self.m = m
        self.f0, self.f1, self.f2, self.g0, self.g1, self.g3 = extra
        deg = n // 4 - 1
        self.sizes = (deg - len(self.f0), deg - len(self.f1), deg - len(self.f2), deg - len(self.g3))
        assert sum(self.sizes) == m
        top, bot = self.f0 | self.g1, self.f1 | self.g0

        def raw_r(v):
            return root(top, v, p) * pow(root(bot, v, p), -1, p) % p
        self.scale = pow(raw_r(e), -1, p)
        assert all(raw_r(s) * self.scale % p == 1 for s in self.f2 & self.g3), "marking violates R = 1"
        self.rval = {v: raw_r(v) * self.scale % p for v in self.pool}
        self.exponents = {v: 2 * int(v in self.f0) + int(v in self.f2) + int(v in self.g3)
                          - 3 * int(v in self.f1) - int(v in self.g0) for v in marked}
        exceptional = {v for v in marked if self.exponents[v] % 2}
        self.xextra = exceptional ^ self.f0 ^ self.f1
        self.yextra = exceptional ^ self.f2 ^ self.f1
        dset = set(self.pool) | exceptional
        self.eta = charbit(-1, p)
        idx = {v: i for i, v in enumerate(self.pool)}
        self.idx = idx
        self.prow = []
        self.dchar, self.ex, self.ey, self.rho, self.sigma = [], [], [], [], []
        for v in self.pool:
            self.prow.append(sum(charbit(v - u, p) << j for j, u in enumerate(self.pool) if u != v))
            self.dchar.append(charbit(root(dset - {v}, v, p), p))
            self.ex.append(charbit(root(self.xextra, v, p), p))
            self.ey.append(charbit(root(self.yextra, v, p), p))
            self.rho.append(charbit(self.rval[v], p))
            self.sigma.append(charbit(1 - self.rval[v], p) if self.rval[v] != 1 else 0)

    def system(self, twist):
        m = self.m
        rows = []
        B0, B1 = 1 << (2 * m), 1 << (2 * m + 1)
        for i in range(m):
            dl = self.dchar[i] ^ twist
            r0 = self.prow[i] | (B0)
            if dl:
                r0 ^= 1 << i
            if self.rho[i]:
                r0 ^= 1 << (m + i)
            rows.append((r0, self.ex[i]))
            r1 = (self.prow[i] << m) | B1
            if self.sigma[i]:
                r1 ^= 1 << i
            if dl ^ self.eta:
                r1 ^= 1 << (m + i)
            rows.append((r1, self.ey[i]))
        return rows

    def homogeneous_corank(self, twist):
        m = self.m
        rows = [(r & ((1 << (2 * m)) - 1), 0) for r, _ in self.system(twist)]
        part, basis = solve_f2(rows, 2 * m)
        return len(basis)

    def solutions(self, twist, limit=20):
        m = self.m
        res = solve_f2(self.system(twist), 2 * m + 2)
        if res is None:
            return None, 0
        part, basis = res
        if len(basis) > limit:
            return None, len(basis)
        sols = []
        for t in range(1 << len(basis)):
            v = part
            for j, bv in enumerate(basis):
                if t >> j & 1:
                    v ^= bv
            sols.append(v)
        return sols, len(basis)

    def colours(self, sol):
        m = self.m
        xm = sol & ((1 << m) - 1)
        ym = (sol >> m) & ((1 << m) - 1)
        s = [set(), set(), set(), set()]
        for i, v in enumerate(self.pool):
            x, y = xm >> i & 1, ym >> i & 1
            s[{(0, 1): 0, (0, 0): 1, (1, 0): 2, (1, 1): 3}[(x, y)]].add(v)
        return s

    def balanced(self, s):
        if any(len(t) != sz for t, sz in zip(s, self.sizes)):
            return False
        # a site with R = 1 cannot carry x = 1 (colours 2, 3)
        return not any(self.rval[v] == 1 for v in (s[2] | s[3]))

    def exact(self, s):
        p = self.p
        s0, s1, s2, s3 = s

        def ratio(top, bottom, v):
            return root(top, v, p) * pow(root(bottom, v, p), -1, p) % p
        fv = {ratio(s0 | self.f0, s1 | self.f1, v) for v in (s2 | self.f2)}
        gv = {ratio(s0 | self.g0, s1 | self.g1, v) for v in (s3 | self.g3)}
        return len(fv) == 1 and len(gv) == 1 and next(iter(gv)) == self.scale * next(iter(fv)) % p


_QSYM = {}


def _quartic_symbols(p):
    """Map from the four 4th roots of unity to Z/4, using the same generator choice
    (least i with i^2 = -1) as the record's census."""
    if p not in _QSYM:
        nr = next(g for g in range(2, p) if pow(g, (p - 1) // 2, p) == p - 1)
        r = pow(nr, (p - 1) // 4, p)
        fourth = min(r, p - r)
        assert fourth * fourth % p == p - 1
        _QSYM[p] = {pow(fourth, j, p): j for j in range(4)}
    return _QSYM[p]


def quartic_pass(mk, s):
    """Quartic test of four-fiber-quadratic-characters.md for the partition s."""
    p = mk.p
    if p % 4 != 1:
        return None
    s0, s1, s2, s3 = s
    symbols = _quartic_symbols(p)

    def q(v):
        return symbols[pow(v % p, (p - 1) // 4, p)]

    def ratio(top, bottom, v):
        return root(top, v, p) * pow(root(bottom, v, p), -1, p) % p
    exponents = {u: ex for u, ex in mk.exponents.items() if ex}
    pool = set(mk.pool)
    eta = q(-1)
    pre = []
    for v in mk.pool:
        unit = root(pool - {v}, v, p) * prod(pow(v - u, ex % 4, p) for u, ex in exponents.items()) % p
        r = mk.rval[v]
        pre.append((v, q(unit), q(r), q(1 - r) if r != 1 else 0,
                    q(ratio((s0 | mk.f0) - {v}, (s1 | mk.f1) - {v}, v)),
                    q(ratio((s2 | mk.f2) - {v}, (s1 | mk.f1) - {v}, v))))
    for delta0 in range(4):
        refs = set()
        for v, d4, rho, sigma, q0, q1 in pre:
            delta = d4 + delta0
            if v in s0:
                exp = (delta - 2 * eta - rho, eta)
            elif v in s1:
                exp = (-delta, -delta)
            elif v in s2:
                exp = (0, delta - sigma)
            else:
                exp = (rho, eta + sigma)
            refs.add(((exp[0] - q0) % 4, (exp[1] - q1) % 4))
            if len(refs) > 1:
                break
        if len(refs) == 1:
            return True
    return False


def survey(m_obj, quartic=False):
    out = {}
    for twist in (0, 1):
        sols, dim = m_obj.solutions(twist)
        if sols is None:
            out[twist] = (dim, None, None, None, None)
            continue
        bal = [m_obj.colours(s) for s in sols]
        bal = [s for s in bal if m_obj.balanced(s)]
        qp = sum(1 for s in bal if quartic_pass(m_obj, s)) if quartic else None
        ex = [s for s in bal if m_obj.exact(s)]
        out[twist] = (dim, len(sols), len(bal), qp, len(ex))
    return out


MAXSIX = 150


def six_tuples(n, p):
    """All admissible (a,...,f) with a = 1: R(e) = R(f), all six distinct in H."""
    H = subgroup(p, n)
    Hs = set(H)
    a = 1
    out = []
    for b in H:
        if b == a:
            continue
        for c in H:
            if c in (a, b):
                continue
            for d in H:
                if d in (a, b, c):
                    continue
                for e in H:
                    if e in (a, b, c, d):
                        continue
                    t = (e - b) * (e - c) * pow((e - d) * (e - a), -1, p) % p
                    A2 = (1 - t) % p
                    if A2 == 0:
                        continue
                    f = (b * c - t * d * a) * pow(A2 * e, -1, p) % p
                    if f in Hs and f not in (a, b, c, d, e):
                        out.append((a, b, c, d, e, f))
    return out


def six_tuples_random(n, p, count, rng):
    """count uniform admissible six-tuples with a = 1, by rejection sampling."""
    H = subgroup(p, n)
    Hs = set(H)
    out = []
    while len(out) < count:
        a = 1
        b, c, d, e = rng.sample(H[1:], 4)
        t = (e - b) * (e - c) * pow((e - d) * (e - a), -1, p) % p
        A2 = (1 - t) % p
        if A2 == 0:
            continue
        f = (b * c - t * d * a) * pow(A2 * e, -1, p) % p
        if f in Hs and f not in (a, b, c, d, e):
            out.append((a, b, c, d, e, f))
    return out


CENSUS_LIMIT = 14  # markings with a larger affine solution space are reported as unchecked


def _expansions(H, base, shape):
    rest = [v for v in H if v not in base]
    for u in rest:
        for v in rest:
            if u != v:
                yield base + (u, v)


def _census_worker(args):
    n, p, shape, chunk = args
    H = subgroup(p, n)
    res = {"markings": 0, "solutions": 0, "balanced": 0, "quartic": 0, "exact": 0, "unchecked": 0}
    found = []
    for base in chunk:
        for marked in _expansions(H, base, shape):
            if True:
                try:
                    mk = Marking(p, H, marked, shape)
                except (AssertionError, ValueError, ZeroDivisionError):
                    continue
                res["markings"] += 1
                for twist in (0, 1):
                    sols, dim = mk.solutions(twist, limit=CENSUS_LIMIT)
                    if sols is None:
                        if dim > CENSUS_LIMIT:
                            res["unchecked"] += 1
                        continue
                    res["solutions"] += len(sols)
                    for s in sols:
                        col = mk.colours(s)
                        if not mk.balanced(col):
                            continue
                        res["balanced"] += 1
                        if quartic_pass(mk, col):
                            res["quartic"] += 1
                        if mk.exact(col):
                            res["exact"] += 1
                            found.append((marked, twist, [sorted(t) for t in col]))
    return res, found


def census_all(n, p, workers, shape="complete"):
    """Every marking of the given shape with its first site equal to 1
    (complete by rotation invariance)."""
    from multiprocessing import Pool
    H = subgroup(p, n)
    if shape == "complete":
        six = six_tuples(n, p)
    elif shape == "missing":
        six = [(1, b, c, d) for b in H for c in H for d in H if len({1, b, c, d}) == 4]
    else:
        six = [(1, d) + () for d in H if d != 1]
        six = [(1, d, e) for (_, d) in six for e in H if e not in (1, d)]
    chunks = [(n, p, shape, six[i::workers * 8]) for i in range(workers * 8)]
    tot = {"markings": 0, "solutions": 0, "balanced": 0, "quartic": 0, "exact": 0, "unchecked": 0}
    found = []
    with Pool(workers) as pool:
        for done, (res, fd) in enumerate(pool.imap_unordered(_census_worker, chunks)):
            print("  chunk %d/%d %s" % (done + 1, len(chunks), res), file=sys.stderr, flush=True)
            for k in tot:
                tot[k] += res[k]
            found.extend(fd)
    print("CENSUS shape=%s n=%d p=%d base-tuples=%d %s" % (shape, n, p, len(six), tot))
    for fd in found[:20]:
        print("  exact:", fd)
    sys.stdout.flush()


def families(n, p):
    six = six_tuples(n, p)
    rec = sum(1 for a, b, c, d, e, f in six if (a * d - b * c) % p == 0)
    neg = sum(1 for a, b, c, d, e, f in six if (a + d) % p == 0 and (b + c) % p == 0)
    both = sum(1 for a, b, c, d, e, f in six if (a * d - b * c) % p == 0 and (a + d) % p == 0 and (b + c) % p == 0)
    print("n=%d p=%d six-tuples(a=1)=%d reciprocal(ad=bc)=%d antipodal(d=-a,c=-b)=%d both=%d other=%d"
          % (n, p, len(six), rec, neg, both, len(six) - rec - neg + both))


def exhaustive(n, p, zw_per_six, seed, fast=False):
    """Markings with a = 1 (rotation normal form); z, w sampled per six-tuple."""
    rng = random.Random(seed)
    H = subgroup(p, n)
    if fast:
        six = six_tuples_random(n, p, MAXSIX, rng)
        nsix = -1
    else:
        six = six_tuples(n, p)
        nsix = len(six)
    if len(six) > MAXSIX:
        six = rng.sample(six, MAXSIX)
    tot = {"markings": 0, "solutions": 0, "balanced": 0, "quartic": 0, "exact": 0}
    corank_hist = {}
    examples = []
    for (a, b, c, d, e, f) in six:
        rest = [v for v in H if v not in (a, b, c, d, e, f)]
        pairs = [(z, w) for z in rest for w in rest if z != w]
        if zw_per_six and len(pairs) > zw_per_six:
            pairs = rng.sample(pairs, zw_per_six)
        for z, w in pairs:
            mk = Marking(p, H, (a, b, c, d, e, f, z, w))
            sv = survey(mk, quartic=True)
            tot["markings"] += 1
            for t in (0, 1):
                dim, ns, nb, nq, ne = sv[t]
                corank_hist[dim] = corank_hist.get(dim, 0) + 1
                if ns is None:
                    continue
                tot["solutions"] += ns
                tot["balanced"] += nb
                tot["quartic"] += nq
                tot["exact"] += ne
                if ne and len(examples) < 5:
                    examples.append((a, b, c, d, e, f, z, w, t))
    print("n=%d p=%d six-tuples(a=1)=%d sampled=%d %s affine-dim-hist=%s"
          % (n, p, nsix, len(six), tot, dict(sorted(corank_hist.items()))))
    for ex in examples:
        print("  exact example marking+twist", ex)
    sys.stdout.flush()


def subgroup(p, n):
    for g in range(2, p):
        w = pow(g, (p - 1) // n, p)
        if pow(w, n // 2, p) != 1:
            return [pow(w, i, p) for i in range(n)]


def selftest():
    p = 17
    H = list(range(1, 17))
    expect = {5: [0, 0], 8: [0, 1], 16: [2, 0]}
    for w, exp in expect.items():
        mk = Marking(p, H, (2, 3, 6, 9, 4, 13, 1, w))
        sv = survey(mk, quartic=True)
        got = [sv[t][2] for t in (0, 1)]
        assert [sv[t][3] for t in (0, 1)] in ([0, 0], [0, 1]) and sum(sv[t][3] for t in (0, 1)) == (1 if w == 8 else 0)
        print("w=%d survey=%s balanced per twist=%s expected %s" % (w, sv, got, exp))
        assert got == exp
    for shape, marked, exp_bal, exp_q, exp_ex in (("missing", (5, 13, 11, 3, 7, 1), [0, 1], 1, 1),
                                                  ("triple", (16, 5, 15, 9, 1), [1, 1], 2, 2)):
        mk = Marking(p, H, marked, shape)
        sv = survey(mk, quartic=True)
        got = [sv[t][2] for t in (0, 1)]
        q = sum(sv[t][3] for t in (0, 1))
        ex = sum(sv[t][4] for t in (0, 1))
        print("%s %s survey=%s" % (shape, marked, sv))
        assert got == exp_bal and q == exp_q and ex == exp_ex
    print("selftest ok")


def random_markings(p, n, trials, seed):
    rng = random.Random(seed)
    H = subgroup(p, n)
    Hs = set(H)
    found = 0
    stats = {}
    attempts = 0
    while found < trials and attempts < 10 ** 7:
        attempts += 1
        a, b, c, d, f = rng.sample(H, 5)
        # other root e of (X-a)(X-d) t - (X-b)(X-c) where t = raw_r(f)^-1 ... R(e)=R(f)
        t = (f - b) * (f - c) * pow((f - d) * (f - a), -1, p) % p  # raw_r(f)
        # raw_r(X) = t  <=>  (X-b)(X-c) - t (X-d)(X-a) = 0, roots f and e
        A2 = (1 - t) % p
        if A2 == 0:
            continue
        A0 = (b * c - t * d * a) % p
        e = A0 * pow(A2 * f, -1, p) % p
        if e not in Hs or e in (a, b, c, d, f):
            continue
        rest = [v for v in H if v not in (a, b, c, d, e, f)]
        z, w = rng.sample(rest, 2)
        mk = Marking(p, H, (a, b, c, d, e, f, z, w))
        sv = survey(mk)
        cor = (mk.homogeneous_corank(0), mk.homogeneous_corank(1))
        key = (cor, tuple(sv[t][1] for t in (0, 1)), tuple(sv[t][2] for t in (0, 1)), tuple(sv[t][3] for t in (0, 1)))
        stats[key] = stats.get(key, 0) + 1
        found += 1
    print("p=%d n=%d markings=%d attempts=%d" % (p, n, found, attempts))
    for k, v in sorted(stats.items(), key=lambda kv: -kv[1]):
        print("  corank=%s solutions=%s balanced=%s exact=%s : %d" % (k[0], k[1], k[2], k[3], v))


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[1] in ("-h", "--help"):
        print(__doc__)
    elif sys.argv[1] == "--selftest":
        selftest()
    elif sys.argv[1] == "--families":
        families(int(sys.argv[2]), int(sys.argv[3]))
    elif sys.argv[1] == "--census":
        census_all(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]),
                   sys.argv[5] if len(sys.argv) > 5 else "complete")
    elif sys.argv[1] == "--sample-fast":
        exhaustive(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), fast=True)
    elif sys.argv[1] in ("--sample", "--exhaustive"):
        exhaustive(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
    elif sys.argv[1] == "--random":
        random_markings(int(sys.argv[3]), int(sys.argv[2]), int(sys.argv[4]), int(sys.argv[5]))
