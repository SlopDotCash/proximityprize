"""Regenerate production list certificates with compressed Taylor ranks.

Uses exact rational arithmetic and the hypotheses in compressed-contact.md.
Run with Python 3 and assertions enabled.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: compressed_contact.py")


import json
from functools import lru_cache

if __package__:
    from . import brion_bands as br
    from . import shared_contact as sc
else:
    import brion_bands as br
    import shared_contact as sc

ci = sc.ci
mp = sc.mp
N = sc.N

AGREEMENTS = (724180944, 475751974, 312993089, 206922169)
PROFILES = tuple(
    (A, *profile[1:]) for A, profile in zip(AGREEMENTS, sc.PROFILES, strict=True)
)


def board(m, W, v, c):
    b = mp.tq.Board(m, W, v, c)
    base = sum(mp.base_layers(b))
    positive = br.H(m, W, v, c)
    b.r = base + positive
    assert b.r >= 0
    b.audit = {"support": (m, W, v, c), "rank": b.r, "base": base, "positive": positive}
    return b


class Compressed(ci.Certificate):
    def __init__(self, index):
        self.index = index
        self.den = 2 ** (index + 1)
        self.k = N // self.den
        self.D = self.k - 1
        A, l, _, _, _ = PROFILES[index]
        _, (m, W, v, _, _), aux, _, _ = ci.fi.PROFILES[index]
        # Use the rank on the actual primary support. Truncate last
        # degrees with zero source width and repeat on the smaller board.
        while True:
            self.first = b = board(m, W, v, W // 4)
            z = b.count(v, W, W // 4)
            p = v * z - sum(b.count(t, W, W // 4) for t in range(v))
            target = self.D * p + N * b.r
            self.L = target // (z - 1) + 1
            if self.D * v < self.L:
                break
            v = (self.L - 1) // self.D
        assert target + self.L < self.L * z
        b.audit.update(jets=z, moment=p, source_degree=v)
        self.primary = (m, W, v, l, ci.PARAMETERS[index][1])
        m, W, v, c = aux
        self.aux = (m, W, min(v, m * A // self.D), c)
        self.board = board(*self.aux)
        self.moments = lru_cache(maxsize=2)(self.moments)

    def certify(self):
        return sc.certify(self, PROFILES)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    for index in range(len(PROFILES)):
        print(json.dumps(Compressed(index).certify()), flush=True)
