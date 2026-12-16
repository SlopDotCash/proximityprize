"""Merge per-process outputs of twofull_lattice6 (only the largest-|A3| classes of each degree are
canonicalised; raw counts for the rest).  Prints, for each degree m, the maximal |A3| over all
parts, the raw counts by |A3|, the extremal classes (pullback / primitive), and the MCA-instance
checks at this quotient length.

usage: python3 merge_twofull6.py n tmin nproc
"""
import sys, json
from collections import defaultdict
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


def _size(key, tmin, n, part):
    if not key.isdecimal() or len(key) > len(str(n)) or not tmin <= int(key) <= n:
        sys.exit(f"{part}: invalid third-fibre size: {key!r}")
    return int(key)


def _config(c, k, m, tmin, n, part):
    # A class is three disjoint fibres of mu_n of sizes m, m and c; the
    # printed score/benefit use the claimed m and c, so a part whose
    # fibres do not match them must not be reported at face value.
    if (type(c) is not int or not tmin <= c <= n or not isinstance(k, list)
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
    raw = defaultdict(lambda: defaultdict(int))
    ext = defaultdict(dict)
    extended = 0
    for part, d in _parts(n, tmin, nproc):
        st = d.get("stats")
        if (not isinstance(st, dict) or type(st.get("extended")) is not int
                or st["extended"] < 0 or not isinstance(st.get("raw_by_m"), dict)):
            sys.exit(f"{part}: expected census stats with extended and raw_by_m")
        extended += st["extended"]
        for key, cnts in st["raw_by_m"].items():
            m = _degree(key, n, part)
            if not isinstance(cnts, dict) or not cnts:
                sys.exit(f"{part}: invalid raw counts for degree {m}")
            for ckey, count in cnts.items():
                c = _size(ckey, tmin, n, part)
                if type(count) is not int or count < 1:
                    sys.exit(f"{part}: invalid raw count for degree {m}")
                raw[m][c] += count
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
                _config(c, k, m, tmin, n, part)
                ext[m][json.dumps(k)] = (c, k)
    # Raw counts and canonicalised classes must describe the same census:
    # a degree present in only one, or an extremal class above the raw
    # maximum, would otherwise be silently dropped from the summary.
    for m in sorted(set(raw) | set(ext)):
        if m not in raw or m not in ext:
            sys.exit(f"degree {m}: raw counts and extremal classes disagree")
        if ext[m] and max(c for c, _ in ext[m].values()) > max(raw[m]):
            sys.exit(f"degree {m}: extremal class above the raw maximum |A3|")
        if not any(c == max(raw[m]) for c, _ in ext[m].values()):
            sys.exit(f"degree {m}: no extremal class at the raw maximum |A3|")
    pull = lambda k: all(set((x + n // 2) % n for x in F) == set(F) for F in k)
    print(f"two-full census on mu_{n}, |A3| >= {tmin}; extended leaves {extended}")
    best = {}
    for m in sorted(raw):
        b = max(raw[m])
        best[m] = b
        exts = [v for v in ext[m].values() if v[0] == b]
        types = defaultdict(int)
        for c, k in exts:
            types['pullback' if pull(k) else 'primitive'] += 1
        print(f"  m={m:3d}: raw counts by |A3| {dict(sorted(raw[m].items(), reverse=True))}; max |A3| = {b}: "
              f"r = {2*m+b}, score {m+2*b} (3F={3*F_full(n,m)}), benefit {b} (F={F_full(n,m)}); extremal classes {len(exts)} {dict(types)}")
    odd = sorted(m for m in raw if m % 2 == 1)
    print("  odd degrees present:", odd)
    for c_rate, label in ((4, "rate 1/4"), (8, "rate 1/8")):
        mmax = n // c_rate - 1
        S = max([(m + 2 * best[m], m) for m in best if m <= mmax], default=None)
        B = max([(best[m], m) for m in best if m <= mmax], default=None)
        print(f"  {label}: m <= {mmax}: max two-full score {S} vs {9*n//(4*c_rate)}; benefit {B} vs {3*n//(4*c_rate)}")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: merge_twofull6.py n tmin nproc")
    if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4]):
        sys.exit("usage: merge_twofull6.py n tmin nproc")
    try:
        args = [int(x) for x in sys.argv[1:4]]
    except ValueError:
        sys.exit("n, tmin and nproc must be integers")
    main(*args)
