#!/usr/bin/env python3
"""Exact support-only rank obstruction for the four PositiveJetMca profiles.

Every block gets a matching and a vertex cover of equal size. A separate
verifier checks both certificates, so the search routine is not trusted.
The Lean SupportMatchingObstruction theorem interprets the matching as a
rank witness among arbitrary matrices with that support. No actual Taylor
matrix rank lower bound or new MCA safety claim is made here.

Run from any directory with Python 3; only the standard library is used.
"""
from collections import deque
from math import comb
from probe_positive_jet_mca import PROFILES, N, BUDGET, below, charges


def maximum_matching(edges, row_count):
    """Augmenting paths, with no numeric linear algebra."""
    left = [-1] * len(edges)
    right = [-1] * row_count
    for root in range(len(edges)):
        queue = deque([root])
        parent = {root: None}
        found = None
        while queue and found is None:
            u = queue.popleft()
            for v in edges[u]:
                mate = right[v]
                if mate == -1:
                    found = (u, v)
                    break
                if mate not in parent:
                    parent[mate] = (u, v)
                    queue.append(mate)
        if found is not None:
            u, v = found
            while True:
                left[u] = v
                right[v] = u
                if parent[u] is None:
                    break
                u, v = parent[u]
    # Alternating reachability produces the dual vertex-cover certificate.
    seen_left = {u for u, v in enumerate(left) if v == -1}
    seen_right = set()
    queue = deque(seen_left)
    while queue:
        u = queue.popleft()
        for v in edges[u]:
            if v == left[u] or v in seen_right:
                continue
            seen_right.add(v)
            mate = right[v]
            if mate != -1 and mate not in seen_left:
                seen_left.add(mate)
                queue.append(mate)
    return left, set(range(len(edges))) - seen_left, seen_right


def verify(edges, row_count, matching, cover_left, cover_right):
    """Check primal/dual witnesses without replaying any augmenting path."""
    pairs = [(u, v) for u, v in enumerate(matching) if v != -1]
    assert len({v for _, v in pairs}) == len(pairs)
    assert all(0 <= v < row_count and v in edges[u] for u, v in pairs)
    assert cover_left <= set(range(len(edges)))
    assert cover_right <= set(range(row_count))
    assert all(u in cover_left or v in cover_right
               for u, vs in enumerate(edges) for v in vs)
    assert len(pairs) == len(cover_left) + len(cover_right)
    return len(pairs)


def expansion(t, a, b):
    """Independent repeated multiplication of V^a B^b(V-B+E)^(t-a-b)."""
    terms = {(a, b, 0): 1}
    for _ in range(t-a-b):
        nxt = {}
        for (v, top, e), coefficient in terms.items():
            for key, sign in [((v+1, top, e), 1), ((v, top+1, e), -1),
                              ((v, top, e+1), 1)]:
                nxt[key] = nxt.get(key, 0) + sign*coefficient
        terms = {key: value for key, value in nxt.items() if value}
    return terms


def coefficient(t, a, b, top, e):
    u = t-a-b
    d = top-b
    return (-1)**d * comb(u, e) * comb(u-e, d) if 0 <= e <= u and 0 <= d <= u-e else 0


def small_checks():
    for t in range(9):
        for b in range(t+1):
            for a in range(t-b+1):
                direct = expansion(t, a, b)
                formula = {(t-top-e, top, e): coefficient(t, a, b, top, e)
                           for top in range(t+1) for e in range(t-top+1)
                           if coefficient(t, a, b, top, e)}
                assert direct == formula
    # Exhaust all bipartite graphs with up to three vertices on each side.
    for n, m in [(0, 0), (0, 3), (3, 0), (1, 3), (2, 3), (3, 3)]:
        for mask in range(1 << (n*m)):
            edges = [[v for v in range(m) if mask >> (u*m+v) & 1] for u in range(n)]
            result = verify(edges, m, *maximum_matching(edges, m))
            def brute(u, used):
                if u == n:
                    return 0
                return max([brute(u+1, used)] +
                           [1+brute(u+1, used | {v}) for v in edges[u] if v not in used])
            assert result == brute(0, set())


def block_ranks(m, width, shape, degree):
    totals = []
    changed = 0
    for t in range(degree+1):
        total = 0
        for z in range(width+m):
            columns = [(a, b) for b, f in enumerate(shape)
                       for a in range(max(0, min(f, t-b)+1))
                       if max(width-z, 0) <= a+2*b <= width]
            lo, hi = max(width-z-t, 0), max(width+m-z-t, 0)
            rows = [(top, e) for e in range(t+1)
                    for top in range(max(0, lo-2*e), min(t-e+1, hi-2*e))]
            assert len(rows) == below(t, hi)-below(t, lo)
            edges = [[i for i, (top, e) in enumerate(rows)
                      if top >= b and t-top-e >= a] for a, b in columns]
            matching, cover_left, cover_right = maximum_matching(edges, len(rows))
            rank = verify(edges, len(rows), matching, cover_left, cover_right)
            # Each matched entry is also independently a nonzero integer Taylor coefficient.
            assert all(coefficient(t, *columns[u], *rows[v]) != 0
                       for u, v in enumerate(matching) if v != -1)
            total += rank
            changed += rank < min(len(rows), len(columns))
        totals.append(total)
    return totals, changed


def with_ranks(rate, agreement, m, cut, shape, caps, ranks):
    k = N//rate
    dim = moment = 0
    for b, f in enumerate(shape):
        for t in range(caps[b]+1):
            for a in range(max(0, min(t-b, f)+1)):
                count = m*agreement + a + 2*b - (k-1)*t
                assert count > 0
                dim += count
                moment += t*count
    surplus = dim - N*sum(ranks)
    if surplus <= 0:
        return None
    h = max(caps[0], (moment-N*sum(t*r for t, r in enumerate(ranks)))//surplus)
    c3, c2, low = charges(k, agreement, h, cut)
    cost = h + low*sum(t*t for t in range(caps[0]+1))
    for b, cap in enumerate(caps[:-1]):
        t = cap-b
        jet = 1+2*k*(t-1)
        cost += c3*jet**3+c2*t*jet**2
    return h, cost


EXPECTED = {
    2: (73452, 12, 739317123, 1081, 154002492515306282729409378727728078140),
    4: (92439, 25, 497336298, 1475, 154064719423152348323933709932933892273),
    8: (111557, 10, 334447970, 1937, 154026921935834717799339163013107407428),
    16: (137077, 42, 225785725, 2294, 154078875268774233930789537685168578955),
}


def main():
    small_checks()
    for rate, agreement, m, width, cut, shape, caps, h, dim, oldrank, surplus, cost in PROFILES:
        ranks, changed = block_ranks(m, width, shape, caps[0])
        lo = max(cut, ((N//rate-1)*caps[0]+m-1)//m)
        hi = agreement
        while lo < hi:
            mid = (lo+hi)//2
            result = with_ranks(rate, mid, m, cut, shape, caps, ranks)
            if result is not None and result[1] <= BUDGET:
                hi = mid
            else:
                lo = mid+1
        result = with_ranks(rate, lo, m, cut, shape, caps, ranks)
        predecessor = with_ranks(rate, lo-1, m, cut, shape, caps, ranks)
        assert result is not None and result[1] <= BUDGET
        assert (sum(ranks), changed, lo, *result) == EXPECTED[rate]
        assert predecessor is None or predecessor[1] > BUDGET
        print(f'rate=1/{rate} blocks={(caps[0]+1)*(width+m)} changed={changed} '
              f'structural_rank={sum(ranks)} old_rank={oldrank} saving={oldrank-sum(ranks)}', flush=True)
        print(f'  fixed-profile support-only best agreement={lo}; '
              f'extra errors={agreement-lo}; height={result[0]}', flush=True)
        print(f'  charge={result[1]}; A-1 charge={predecessor}', flush=True)
    print('PASS: exact expansion, exhaustive small matching tests, every production primal/dual certificate')
    print('LIMIT: fixed profiles and support-only ranks; no actual Taylor-rank lower bound or new MCA theorem')


if __name__ == '__main__':
    main()
