"""Lane 27 joint-search helpers: exact-integer pinned cost with retained heights, fast
rectangular-cover ranks, and least agreement threshold. Arithmetic only."""
import sys
sys.path.insert(0, "scripts/probes")
from probe_positive_jet_mca import N, BUDGET, below
from probe_positive_jet_covers import high_count


def unit(t):
    return max(1, 2 * (t - 1))


def D(r, t, h):
    return h * unit(t) ** (r + 1) + (r + 1) * t * max(1, 2 * h) * unit(t) ** r


def cost(k, A, H, caps, shift=1, low=True, lowshift=False):
    Rc = -(-k * N // A)
    e = len(caps) - 1
    top = sum(D(2, caps[z] - z, H - shift * z) * Rc ** 3 for z in range(e))
    if not low:
        return H + top
    # with lowshift, a low stage at jet total degree t is charged at H - z_min(t) = H (z may be 0)
    return H + top + sum(D(0, t, H) * Rc + D(1, t, H) * Rc ** 2 for t in range(caps[0] + 1))


def height(k, A, m, fs, caps, ranks):
    dim = mom = 0
    for b, f in enumerate(fs):
        for t in range(b, caps[b] + 1):
            na = min(t - b, f) + 1
            base = m * A - (k - 1) * t + 2 * b
            if base <= 0:
                return None
            s = na * base + na * (na - 1) // 2
            dim += s
            mom += t * s
    R = sum(ranks)
    gap = dim - N * R
    if gap <= 0:
        return None
    loss = mom - N * sum(t * r for t, r in enumerate(ranks))
    H = max(caps[0], loss // gap)
    if (H + 1) * gap - loss <= 0:
        H += 1
    return H


def ok(k, A, m, W, fs, caps, ranks, shift=1, low=True):
    if any(f + 2 * b > W for b, f in enumerate(fs)):
        return None
    if not all((k - 1) * c <= m * A for c in caps):
        return None
    H = height(k, A, m, fs, caps, ranks)
    if H is None:
        return None
    e = len(caps) - 1
    if H < shift * e:
        return None
    h0 = H - shift * e
    if ((N - k) // max(1, 2 * h0) + 2) * A > k * N:
        return None
    if cost(k, A, H, caps, shift, low) > BUDGET:
        return None
    return H


def least(k, m, W, fs, caps, ranks, shift=1, low=True, hi=None):
    lo = k
    if hi is None:
        hi = N
    if ok(k, hi, m, W, fs, caps, ranks, shift, low) is None:
        return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(k, mid, m, W, fs, caps, ranks, shift, low) is not None:
            hi = mid
        else:
            lo = mid
    return hi


def ranks_rect(m, w, fs, v):
    """Grade ranks bounded by the best rectangular cover (no parent improvements)."""
    ranks = []
    for t in range(v + 1):
        total = 0
        for z in range(w + m):
            lo, hi = max(w - z - t, 0), max(w + m - z - t, 0)
            cb = [0] * (len(fs) + 1)  # columns with b-value < cut
            ncols = 0
            for b, f in enumerate(fs):
                c = sum(1 for a in range(max(0, min(f, t - b) + 1)) if max(w - z, 0) <= a + 2 * b <= w)
                ncols += c
                cb[b + 1] = cb[b] + c
            best = min(high_count(t, lo, hi, 0, 0), ncols)
            for b in range(1, len(fs) + 1):
                cand = high_count(t, lo, hi, 0, b) + cb[b]
                if cand < best:
                    best = cand
            total += best
        ranks.append(total)
    return ranks


def parent_bound(t, lo, hi, w, fs, ncols, h, i, j, k):
    """Closed-form parent bound of `probe_cubic_parent_mca.check_parent` (verified there)."""
    from probe_cubic_parent_mca import residuals
    if i + 2 * j + 3 * k + h > t:
        return None
    u = residuals(t, lo, w, fs, h, i, j, k)
    if not u:
        return None
    order = i + 2 * j + 2 * k + h
    n = max(t - (i + 2 * j + 3 * k + h), 0)
    ro = sum(b + 2 * e < max(hi - order, 0) for e in range(n + 1) for b in range(n - e + 1))
    return ncols - len(u) + ro


PARENTS = [(h, i, j, k) for h in range(2) for i in range(7) for j in range(11) for k in range(11)]


def cell(t, z, m, w, fs, search):
    from probe_cubic_parent_mca import source
    lo, hi = max(w - z - t, 0), max(w + m - z - t, 0)
    cb = [0] * (len(fs) + 1)
    ncols = 0
    for b, f in enumerate(fs):
        c = sum(1 for a in range(max(0, min(f, t - b) + 1)) if max(w - z, 0) <= a + 2 * b <= w)
        ncols += c
        cb[b + 1] = cb[b] + c
    best = min(high_count(t, lo, hi, 0, 0), ncols)
    for b in range(1, len(fs) + 1):
        best = min(best, high_count(t, lo, hi, 0, b) + cb[b])
    par = None
    if search and ncols and best:
        slo = max(w - z, 0)
        assert len(source(t, slo, w, fs)) == ncols
        for p in PARENTS:
            pb = parent_bound(t, slo, hi, w, fs, ncols, *p)
            if pb is not None and pb < best:
                best, par = pb, p
    return best, par


def ranks_parents(m, w, fs, v, tmax=80, pool=None):
    cells = [(t, z) for t in range(v + 1) for z in range(w + m)]
    args = [(t, z, m, w, fs, t <= tmax) for t, z in cells]
    res = pool.starmap(cell, args, chunksize=8) if pool else [cell(*a) for a in args]
    ranks = [0] * (v + 1)
    parents = []
    for (t, z), (b, p) in zip(cells, res):
        ranks[t] += b
        if p is not None:
            parents.append((t, z) + p)
    return ranks, parents


def cell_full(t, z, m, w, fs, search=True):
    """Best rectangular cut, a Lean `topCut` exception if it beats `defaultCut`, and a parent."""
    from probe_cubic_parent_mca import source
    lo, hi = max(w - z - t, 0), max(w + m - z - t, 0)
    cb = [0] * (len(fs) + 1)
    ncols = 0
    for b, f in enumerate(fs):
        c = sum(1 for a in range(max(0, min(f, t - b) + 1)) if max(w - z, 0) <= a + 2 * b <= w)
        ncols += c
        cb[b + 1] = cb[b] + c
    nrows = high_count(t, lo, hi, 0, 0)
    default = 0 if nrows <= ncols else t + 1
    dcost = nrows if default == 0 else ncols
    best, cut = dcost, None
    for b in range(1, len(fs) + 1):
        cand = high_count(t, lo, hi, 0, b) + cb[b]
        if cand < best:
            best, cut = cand, b
    par = None
    if search and ncols and best:
        slo = max(w - z, 0)
        for p in PARENTS:
            pb = parent_bound(t, slo, hi, w, fs, ncols, *p)
            if pb is not None and pb < best:
                best, par = pb, p
    return best, cut, par


def certificate(m, w, fs, v, tmax=80, pool=None):
    cells = [(t, z) for t in range(v + 1) for z in range(w + m)]
    args = [(t, z, m, w, fs, t <= tmax) for t, z in cells]
    res = pool.starmap(cell_full, args, chunksize=8) if pool else [cell_full(*a) for a in args]
    ranks = [0] * (v + 1)
    cuts, parents = [], []
    for (t, z), (b, c, p) in zip(cells, res):
        ranks[t] += b
        if c is not None:
            cuts.append((t, z, c))
        if p is not None:
            parents.append((t, z) + p)
    return ranks, cuts, parents
