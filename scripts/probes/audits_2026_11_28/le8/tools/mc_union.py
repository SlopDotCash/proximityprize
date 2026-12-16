#!/usr/bin/env python3
"""Monte Carlo estimate of the exact union deficit sum_T (1 - 1/z(T)) * (incidences) for the
ten-fibre eighth-rate witness, sampling T uniformly from each selected mode (exact sampler built
from a 7-node top / 8-block decomposition). Independent of the repository's C++ pair counter."""

import sys as _sys

if __name__ == "__main__":
    if len(_sys.argv) != 3 or _sys.argv[1] not in ("P1", "P2"):
        _sys.exit("usage: mc_union.py WHICH NS")
    try:
        if int(_sys.argv[2]) < 1:
            raise ValueError
    except ValueError:
        _sys.exit("usage: mc_union.py WHICH NS")

import sys, time
import numpy as np
from collections import defaultdict
sys.path.insert(0, '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/le8/tools')
import indep_populations as ip

M = 128; SIZE = 17; H = 2**30 // M
rng = np.random.default_rng(20261128)
def leaves_under(node):
    if node % 2:
        return [node]
    return leaves_under(node // 2) + leaves_under((M - node) // 2)
LEAVES = leaves_under(M // 4)
LIDX = {l: i for i, l in enumerate(LEAVES)}
NODE_LEAVES = {i: [LIDX[l] for l in leaves_under(i)] for i in range(1, 64)}
def node_of(s):
    s %= M
    return min(s, M - s)
REG = list(range(0, M, 16)); EXTRA = [8, 72]; ANCH = sorted(REG + EXTRA)
RESERVED = set(ANCH)
TOP = [32, 16, 48, 8, 56, 24, 40]            # v2 >= 3 nodes
BLOCKS = [4, 60, 28, 36, 12, 52, 20, 44]      # v2 = 2 nodes, DFS order
BLOCK_LEAVES = [NODE_LEAVES[b] for b in BLOCKS]
assert [x for bl in BLOCK_LEAVES for x in bl] == list(range(32))
PATH_TOP = {}  # top nodes above each block
for bi, b in enumerate(BLOCKS):
    PATH_TOP[bi] = [t for t in TOP if set(NODE_LEAVES[b]) <= set(NODE_LEAVES[t])]

def block_configs(bnode, rem4, banned):
    """All oriented configurations in the subtree of bnode with leaf vector rem4 (exact)."""
    def rec(node, rem):
        opts = tuple(s for s in (node, M - node) if s not in banned)
        out = []
        for occ in range(0, min(len(opts), min(rem)) + 1):
            picks = [()] if occ == 0 else ([(s,) for s in opts] if occ == 1 else [opts])
            if node % 2:
                if rem[0] == occ:
                    out.extend(picks)
                continue
            r2 = tuple(x - occ for x in rem); h = len(r2) // 2
            L = rec(node // 2, r2[:h]); R = rec((M - node) // 2, r2[h:])
            for p in picks:
                for l in L:
                    for r in R:
                        out.append(p + l + r)
        return out
    return rec(bnode, tuple(rem4))

def conv(A, B):
    FA = np.fft.fft(A, axis=1); FB = np.fft.fft(B, axis=1)
    out = np.zeros_like(FA)
    for s in range(SIZE + 1):
        acc = np.zeros(256, dtype=complex)
        for s1 in range(s + 1):
            acc += FA[s1] * FB[s - s1]
        out[s] = acc
    res = np.fft.ifft(out, axis=1).real
    res[res < 0.5] = 0.0
    return np.rint(res)

def mode_of(T, b):
    v = [0] * 32
    tot = 0
    for j in T:
        s = (j - b) % M
        for i in NODE_LEAVES[node_of(s)]:
            v[i] += 1
        tot += s
    return tuple(v), tot % 256

def prepare_mode(a, v, e):
    banned = {(x - a) % M for x in ANCH}
    top_opts = []
    for t in TOP:
        opts = tuple(s for s in (t, M - t) if s not in banned)
        choices = [()]
        if len(opts) >= 1:
            choices += [(s,) for s in opts]
        if len(opts) == 2:
            choices.append(opts)
        top_opts.append(choices)
    tops = []
    # enumerate top configurations
    def rec(k, picks):
        if k == len(TOP):
            tops.append(list(picks)); return
        for c in top_opts[k]:
            picks.append(c); rec(k + 1, picks); picks.pop()
    rec(0, [])
    cache = {}
    prepared = []
    for picks in tops:
        occ = {t: len(c) for t, c in zip(TOP, picks)}
        elems = [s for c in picks for s in c]
        if len(elems) > SIZE:
            continue
        rems = []
        ok = True
        for bi in range(8):
            above = sum(occ[t] for t in PATH_TOP[bi])
            rem = [v[i] - above for i in BLOCK_LEAVES[bi]]
            if min(rem) < 0:
                ok = False; break
            rems.append(tuple(rem))
        if not ok:
            continue
        # also top occupancy cannot exceed leaf values along paths: guaranteed by rem >= 0
        tabs = []
        lists = []
        for bi in range(8):
            key = (BLOCKS[bi], rems[bi])
            if key not in cache:
                cfgs = block_configs(BLOCKS[bi], rems[bi], banned)
                tab = np.zeros((SIZE + 1, 256))
                groups = defaultdict(list)
                for cfg in cfgs:
                    if len(cfg) <= SIZE:
                        tab[len(cfg), sum(cfg) % 256] += 1
                        groups[(len(cfg), sum(cfg) % 256)].append(cfg)
                cache[key] = (tab, groups)
            tabs.append(cache[key][0]); lists.append(cache[key][1])
        if any(t.sum() == 0 for t in tabs):
            continue
        p = [conv(tabs[0], tabs[1]), conv(tabs[2], tabs[3]), conv(tabs[4], tabs[5]), conv(tabs[6], tabs[7])]
        q = [conv(p[0], p[1]), conv(p[2], p[3])]
        S = SIZE - len(elems); E = (e - sum(elems)) % 256
        # completions = sum_s,e q0[s,e] q1[S-s, E-e]
        idx = (E - np.arange(256)) % 256
        W = q[0][:S + 1, :] * q[1][S::-1, :][:, idx]
        cnt = W.sum()
        if cnt > 0:
            prepared.append((cnt, elems, tabs, lists, p, q, S, E))
    total = sum(x[0] for x in prepared)
    return prepared, total

def split(L, R, S, E):
    idx = (E - np.arange(256)) % 256
    W = L[:S + 1, :] * R[S::-1, :][:, idx]
    flat = W.ravel(); tot = flat.sum()
    k = rng.choice(flat.size, p=flat / tot)
    s1, e1 = divmod(k, 256)
    return (s1, e1), (S - s1, (E - e1) % 256)

def sample_mode(prep, nsamp):
    weights = np.array([x[0] for x in prep]); weights = weights / weights.sum()
    picks = rng.choice(len(prep), size=nsamp, p=weights)
    out = []
    for k in picks:
        cnt, elems, tabs, lists, p, q, S, E = prep[k]
        (sa, ea), (sb, eb) = split(q[0], q[1], S, E)
        targets = []
        for (pp, (ss, ee)) in ((0, (sa, ea)), (1, (sb, eb))):
            (s1, e1), (s2, e2) = split(p[2 * pp], p[2 * pp + 1], ss, ee)
            for (bb, (s_, e_)) in ((2 * pp, (s1, e1)), (2 * pp + 1, (s2, e2))):
                (u1, f1), (u2, f2) = split(tabs[2 * bb], tabs[2 * bb + 1], s_, e_)
                targets.append((2 * bb, (u1, f1))); targets.append((2 * bb + 1, (u2, f2)))
        T = list(elems)
        for bi, key in targets:
            lst = lists[bi][key]
            T.extend(lst[rng.integers(len(lst))])
        out.append(T)
    return out

def main(label, gain, slots, nsamples):
    t0 = time.time()
    rows = {}
    for a in ANCH:
        banned = {(s - a) % M for s in ANCH}
        cnt = ip.make_counter(banned)
        residue = (8 - SIZE * a) % M
        vecs = ip.extra_vectors() if a in EXTRA else ip.primary_vectors()
        ranked = []
        for v in vecs:
            hist = cnt(v)
            for e in (residue, residue + M):
                ranked.append((hist.get(e, 0), v, e, a))
        ranked.sort(reverse=True)
        rows[a] = ranked
    cap = H // gain
    pool = [q for a in ANCH for q in rows[a][:cap]]
    pool.sort(reverse=True)
    sel = pool[:slots]
    total = sum(w for w, *_ in sel)
    palettes = defaultdict(set)
    for w, v, e, a in sel:
        palettes[a].add((tuple(v), e))
    print(label, 'selected', len(sel), 'total incidences', total, 'setup', round(time.time() - t0, 1), flush=True)
    deficit_sum = 0.0; nz = 0; n_done = 0; zhist = defaultdict(int)
    pairtype = defaultdict(float)
    for w, v, e, a in sel:
        ns = max(1, int(round(nsamples * w / total)))
        prep, cnt = prepare_mode(a, v, e)
        assert abs(cnt - w) <= 1e-6 * w, (a, cnt, w)
        Ts = sample_mode(prep, ns)
        for T in Ts:
            Tabs = sorted(((s + a) % M) for s in T)
            assert len(set(Tabs)) == SIZE and not (set(Tabs) & RESERVED) and sum(Tabs) % M == 8
            assert mode_of(Tabs, a) == (tuple(v), e)
            members = [b for b in ANCH if mode_of(Tabs, b) in palettes[b]]
            z = len(members)
            assert a in members
            zhist[z] += 1
            # weight each sample by w/ns so that estimates sum over incidences
            wt = w / ns
            deficit_sum += wt * (1 - 1 / z)
            for b in members:
                if b != a:
                    kind = ('ext-ext' if (a in EXTRA and b in EXTRA) else
                            'reg-reg' if (a not in EXTRA and b not in EXTRA) else 'mixed')
                    pairtype[kind] += wt / 2   # each pair seen from both ends in expectation
        n_done += ns
    print(label, 'samples', n_done, 'z-histogram', dict(zhist))
    print(label, 'estimated exact union deficit', round(deficit_sum), 'estimated pair sums', {k: round(x) for k, x in pairtype.items()})
    print(label, 'estimated union', round(total - deficit_sum), 'budget', 2**30 if gain > 10**6 else 2**31, 'time', round(time.time() - t0, 1), flush=True)

if __name__ == '__main__':
    which = sys.argv[1]; ns = int(sys.argv[2])
    if which == 'P1':
        main('P1', 1935832, 39, ns)
    else:
        main('P2', 920700, 82, ns)
