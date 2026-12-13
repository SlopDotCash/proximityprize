"""Generate the four-star cases in docs/research/proximity-gap/line-stars.md."""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path

from line_verify import SITES, P, X, allowed_pairs

ODD = range(1, 16, 2)


def comparison_table():
    """Compare two products directly at four distances, then relabel."""
    table = {}
    for d in (1, 2, 4, 8):
        rest = [i for i in SITES if i not in (0, d)]
        ratio = {i: (X[i] - X[0]) * pow(X[i] - X[d], -1, P) % P for i in rest}
        for c, h in combinations(rest, 2):
            domain = [i for i in rest if i not in (c, h)]
            for left in combinations(domain[1:], 6):
                right = [i for i in domain if i not in left]
                if (
                    prod(ratio[i] for i in left) % P
                    == prod(ratio[i] for i in right) % P
                ):
                    for u in ODD:
                        for a in SITES:
                            pair = tuple(sorted((a, (a + u * d) % 16)))
                            k, j = (a + u * c) % 16, (a + u * h) % 16
                            table.setdefault((*pair, k), set()).add(j)
                            table.setdefault((*pair, j), set()).add(k)
                    break
    return table


def edge(i, j):
    a, b = sorted((i, j))
    return 1 << (16 * a + b)


def stars(allowed):
    """Each record specifies one star and all triples through two of its leaves."""
    for h in SITES:
        for leaves in combinations([i for i in SITES if i != h], 3):
            rep = min(tuple(sorted(u * (a - h) % 16 for a in leaves)) for u in ODD)
            leaf_pairs = list(combinations(leaves, 2))
            options = [sorted(allowed.get((a, b, h), ())) for a, b in leaf_pairs]
            for ends in product(*options):
                triples = {
                    tuple(sorted((*pair, j))) for pair, j in zip(leaf_pairs, ends)
                }
                if any(len(set(t) & set(v)) >= 2 for t, v in combinations(triples, 2)):
                    continue
                assert len(triples) in (1, 3)
                assert (len(triples) == 1) == (leaves in triples)
                ordinary = sum(edge(h, i) for i in leaves)
                covered = sum(
                    edge(a, b) for t in triples for a, b in combinations(t, 2)
                )
                assert not ordinary & covered
                sites = sum(1 << a for a in (h, *leaves))
                line = " ".join(map(str, (h, *leaves, *ends)))
                first = h == 0 and leaves == rep
                yield sites, ordinary | covered, leaves in triples, line, first, rep


def generate(output):
    table = allowed_pairs()
    assert table == comparison_table()
    records = list(stars(table))
    reps = {r[-1] for r in records}
    flat_reps = {r[-1] for r in records if r[2]}
    assert len(records) == 3328 and len(reps) == 14
    assert flat_reps == {(1, 8, 9)}
    print(
        f"{len(records)} records, {len(reps)} supports up to relabelling, "
        f"collinear leaves at {sorted(flat_reps)}"
    )
    histogram = Counter()

    @lru_cache(None)
    def choices(unused):
        # Cover the least unused vertex next. All four sites must be unused.
        start = unused & -unused
        return [
            (mask, pairs, flat, line)
            for mask, pairs, flat, line, _, _ in records
            if mask & start and mask & unused == mask
        ]

    def visit(unused, taken, flats, prefix):
        if not unused:
            histogram[flats] += 1
            if not flats:
                print(prefix, file=output)
            return
        for mask, pairs, flat, line in choices(unused):
            # Two disjoint stars cannot specify the same triple. Each would
            # need two of its own leaves on that triple.
            if not pairs & taken:
                visit(unused ^ mask, taken | pairs, flats + flat, prefix + " " + line)

    for mask, pairs, flat, line, first, _ in records:
        if first:
            visit(0xFFFF ^ mask, pairs, int(flat), line)
    print(
        f"{sum(histogram.values())} seeds by number of collinear leaf triples",
        dict(sorted(histogram.items())),
    )
    assert histogram == {0: 415932, 1: 142876, 2: 28032, 4: 384}


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B star_verify.py SEED_FILE")
    # Refuse an output that would overwrite this probe, its sibling
    # line_verify.py, a Lean source, or an alias (symlink/hardlink/
    # directory), and an unwritable parent, before generating --
    # instead of truncating the named file or tracebacking in open().
    import os
    _out = sys.argv[1]
    _protected = {os.path.realpath(__file__),
                  os.path.realpath(Path(__file__).with_name("line_verify.py"))}
    if (not _out or _out.endswith(os.sep) or _out.lower().endswith(".lean")
            or os.path.islink(_out)
            or os.path.realpath(_out) in _protected
            or (os.path.lexists(_out) and (not os.path.isfile(_out)
                                           or os.stat(_out).st_nlink > 1))):
        raise SystemExit(f"output path must be a plain seed file other than the source: {_out!r}")
    _parent = os.path.dirname(_out) or "."
    if not os.path.isdir(_parent) or not os.access(_parent, os.W_OK):
        raise SystemExit(f"output parent directory is not writable: {_parent}")
    if os.path.lexists(_out) and not os.access(_out, os.W_OK):
        raise SystemExit(f"output file is not writable: {_out}")
    # Check the file we actually opened before truncating it. Even on a
    # case-insensitive volume, a spelling alias must not erase a probe.
    import stat
    flags = os.O_WRONLY | os.O_CREAT | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        with os.fdopen(os.open(_out, flags, 0o666), "w", encoding="utf-8") as stream:
            info = os.fstat(stream.fileno())
            if (not stat.S_ISREG(info.st_mode) or info.st_nlink != 1
                    or any(os.path.samestat(info, os.stat(path)) for path in _protected)):
                raise SystemExit(f"refusing unsafe seed output: {_out!r}")
            stream.truncate()
            generate(stream)
    except OSError as error:
        raise SystemExit(f"cannot write seed output {_out!r}: {error}") from error
