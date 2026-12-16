"""Merge the per-process outputs of twofull_lattice4/5/6 and summarise the two-full census:
for each degree m, the counts of classes by |A3|, the maximum r, score and benefit, and the
classification of the classes with the largest third fibre as x^2-pullbacks (antipodally closed)
or primitive.  Also evaluates the MCA-instance thresholds.

usage: python3 merge_twofull.py n tmin nproc
"""
import sys, json
from collections import Counter, defaultdict
from pathlib import Path


def F_full(n, M):
    best, d = 0, 1
    while d <= M:
        for c in (d, 3 * d):
            if c <= M and 3 * c <= n:
                best = max(best, c)
        d *= 2
    return best


def _degree(key, n, part):
    if not key.isdecimal() or len(key) > len(str(n)) or not 1 <= int(key) <= n:
        sys.exit(f"{part}: invalid census degree: {key!r}")
    return int(key)


def _config(c, k, m, n, part):
    # A class is three disjoint fibres of mu_n of sizes m, m and c; the
    # printed counts/score/benefit use the claimed m and c, so a part
    # whose fibres do not match them must not be counted at face value.
    if (type(c) is not int or not 0 <= c <= n or not isinstance(k, list)
            or len(k) != 3 or any(not isinstance(F, list) for F in k)
            or sorted(len(F) for F in k) != sorted([m, m, c])):
        sys.exit(f"{part}: invalid degree-{m} census entry")
    elements = [x for F in k for x in F]
    if (any(type(x) is not int or not 0 <= x < n for x in elements)
            or len(set(elements)) != len(elements)):
        sys.exit(f"{part}: invalid degree-{m} census entry")


def _unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key: {key!r}")
        obj[key] = value
    return obj


def _parts(n, tmin, nproc):
    seen = set()
    for p in range(nproc):
        part = Path(f"twofull3_n{n}_t{tmin}_p{p}of{nproc}.json")
        # The census writer omits the process suffix in a single-process run.
        if nproc == 1 and not part.exists():
            part = Path(f"twofull3_n{n}_t{tmin}.json")
        if not part.is_file():
            sys.exit(f"missing census part: {part}")
        try:
            info = part.stat()
            identity = (info.st_dev, info.st_ino)
            if identity in seen:
                sys.exit(f"duplicate census part: {part}")
            seen.add(identity)
            data = json.loads(part.read_text(encoding="utf-8"),
                              object_pairs_hook=_unique_object)
        except (OSError, ValueError, RecursionError) as error:
            sys.exit(f"cannot read {part}: {error}")
        if not isinstance(data, dict):
            sys.exit(f"{part}: expected a census object")
        yield part, data


def main(n, tmin, nproc):
    if n < 2 or n & (n - 1):
        sys.exit("n must be a power of two >= 2")
    if not 0 <= tmin <= n:
        sys.exit("tmin must be between 0 and n")
    if nproc < 1:
        sys.exit("nproc must be positive: zero parts is an empty census, not a result")
    output = Path(f"twofull_summary_n{n}.json")
    if output.is_symlink() or (output.exists() and (
            not output.is_file() or output.stat().st_nlink > 1)):
        sys.exit(f"summary must be an unlinked regular file: {output}")
    allc = {}
    for part, d in _parts(n, tmin, nproc):
        for key, lst in d.items():
            if key == "stats":
                continue
            m = _degree(key, n, part)
            if not isinstance(lst, list):
                sys.exit(f"{part}: invalid census list for degree {m}")
            for row in lst:
                if not isinstance(row, list) or len(row) != 2:
                    sys.exit(f"{part}: invalid degree-{m} census entry")
                c, k = row
                _config(c, k, m, n, part)
                if c >= tmin:
                    allc[json.dumps(k)] = (m, c, k)
    bym = defaultdict(list)
    for key, (m, c, k) in allc.items():
        bym[m].append((c, k))

    def pullback(k):
        return all(set((x + n // 2) % n for x in F) == set(F) for F in k)

    print(f"two-full census on mu_{n}, third fibre |A3| >= {tmin}: {len(allc)} classes")
    summary = {}
    for m in sorted(bym):
        lst = bym[m]
        cnt = Counter(c for c, _ in lst)
        best = max(cnt)
        prim = Counter((c, 'full' if c == m else 'partial', 'pullback' if pullback(k) else 'primitive') for c, k in lst)
        F = F_full(n, m)
        print(f"  m={m:2d}: |A3| counts {dict(sorted(cnt.items(), reverse=True))}; max r={2*m+best}, "
              f"score {m+2*best} (3F(n,m)={3*F}), benefit {best} (F={F}); types {dict(prim)}")
        summary[m] = {"counts": dict(cnt), "best": best,
                      "extremal": [k for c, k in lst if c == best][:6]}
    # MCA-instance checks at this quotient length
    for c_rate, label in ((4, "rate 1/4"), (8, "rate 1/8")):
        mmax = n // c_rate - 1
        Sbound = 9 * n // (4 * c_rate)
        Bbound = 3 * n // (4 * c_rate)
        worstS = max([(m + 2 * bym_best, m) for m, bym_best in ((m, max(c for c, _ in bym[m])) for m in bym) if m <= mmax], default=None)
        worstB = max([(bb, m) for m, bb in ((m, max(c for c, _ in bym[m])) for m in bym) if m <= mmax], default=None)
        print(f"  {label}: degrees m <= {mmax}: max two-full score (|A3|>={tmin}) {worstS} vs bound {Sbound}; "
              f"max two-full benefit {worstB} vs bound {Bbound}")
    try:
        output.write_text(
            json.dumps({str(m): v for m, v in summary.items()}), encoding="utf-8")
    except OSError as error:
        sys.exit(f"cannot write twofull_summary_n{n}.json: {error}")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: merge_twofull.py n tmin nproc")
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4]):
        sys.exit("usage: merge_twofull.py n tmin nproc")
    try:
        args = [int(x) for x in sys.argv[1:4]]
    except ValueError:
        sys.exit("n, tmin and nproc must be integers")
    main(*args)
