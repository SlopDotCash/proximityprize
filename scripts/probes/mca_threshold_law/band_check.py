"""Analytic DHCL bands at n = 2^30, 0 <= B <= 2n, checked against dhcl_lp at band interiors."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: band_check.py")

from dhcl import dhcl_lp
n = 2 ** 30; h = n // 4
bands = {
 2: [((0, h - 1), lambda B: B, 'one head'),
     ((h, h + 1), lambda B: h - 1, 'apolar step M(h-1)=h+2'),
     ((h + 2, 2 * h + 1), lambda B: h, 'two heads at N/2'),
     ((2 * h + 2, 3 * h + 5), lambda B: h + 1, 'three power-pencil heads at h+1'),
     ((3 * h + 6, 905969666), lambda B: B // 3, 'three power-pencil heads, floor(B/3)'),
     ((905969667, 1006632961), lambda B: 301989889, 'septic floor 9n/32+1'),
     ((1006632962, 9 * n // 8), lambda B: (B + 3 * n // 4 - 2) // 6 + 1, 'septic slope-6 line'),
     ((9 * n // 8 + 1, 1386916525), lambda B: B // 4 + n // 32, 'septic hole line'),
     ((1386916526, 2 * n), None, 'cyclic cubics 380,283,564 / generic designs')],
 4: [((0, 3 * n // 8), lambda B: B, 'one head'),
     ((3 * n // 8 + 1, 939524097), lambda B: max(3 * n // 8, B // 2), 'two heads'),
     ((939524098, 1006632961), lambda B: 469762049, 'cubic-pencil floor'),
     ((1006632962, 1409286143), lambda B: (B + 27 * n // 16) // 6 + 1, 'cubic-pencil slope-6 line'),
     ((1409286144, 3 * (n // 2) + 2), lambda B: n // 2, 'three planar heads at tau_3 = n/2'),
     ((3 * (n // 2) + 3, 3 * 553648129 - 1), lambda B: B // 3, 'three planar heads floor(B/3)'),
     ((3 * 553648129, 2 * n), lambda B: 553648129, 'planar cubic quartet')],
 8: [((0, 7 * n // 16), lambda B: B, 'one head'),
     ((7 * n // 16 + 1, 2 * 626349397 + 1), lambda B: max(7 * n // 16, B // 2), 'two heads'),
     ((2 * 626349397 + 2, 3 * 626349397 + 2), lambda B: 626349397, 'three planar heads at tau_3'),
     ((3 * 626349397 + 3, 3 * 679477248 + 2), lambda B: B // 3, 'three planar heads floor(B/3)'),
     ((3 * 679477248 + 3, 2 * n), lambda B: 679477248, '3+1 transverse')],
 16: [((0, 15 * n // 32), lambda B: B, 'one head'),
      ((15 * n // 32 + 1, 2 * (5 * n // 8) + 1), lambda B: max(15 * n // 32, B // 2), 'two heads'),
      ((2 * (5 * n // 8) + 2, 3 * (5 * n // 8) + 2), lambda B: 5 * n // 8, 'three planar heads at 5n/8'),
      ((3 * (5 * n // 8) + 3, 2 * n), lambda B: B // 3, 'three planar heads floor(B/3)')],
}
import random
rng = random.Random(11)
for c, bl in bands.items():
    print(f'rate 1/{c}:')
    for (lo, hi), f, name in bl:
        pts = sorted({lo, hi, (lo + hi) // 2} | {rng.randint(lo, hi) for _ in range(3)}) if hi > lo else [lo]
        res = []
        ok = True
        for B in pts:
            e, w, F = dhcl_lp(n, n // c, B)
            exp = f(B) if f else None
            if f is not None and e != exp:
                ok = False
            res.append((B, e, '+'.join(w)))
        tag = 'OK' if ok else 'DIFF'
        print(f'  [{lo:,} .. {hi:,}] ({lo/n:.4f}n..{hi/n:.4f}n) {name}: {tag}; samples ' +
              '; '.join(f'B={B:,}->{e:,} ({w})' for B, e, w in res[:3]))
