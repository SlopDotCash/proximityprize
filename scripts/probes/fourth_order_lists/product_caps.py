"""Check product-dependent auxiliary supports. See product-caps.md.

Each rate has one primary equation. All degree groups use the same
deletion charge and terminal cases. No precomputed ranks are used.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: product_caps.py")


import json
from functools import lru_cache

if __package__:
    from . import compressed_contact as cc
else:
    import compressed_contact as cc

sc = cc.sc
ci = sc.ci

STEPS = (1, 5, 25, 125, 625, 3000, 15000, 75000, 375000, 1800000)
PROFILES = (
    (724077938, 39, (23, 20, 16, 10, 4), (), {}),
    (
        475641313,
        44,
        (27, 25, 22, 19, 14, 9),
        (0, 4),
        {8: (2000000, 6000000, 14000000), 9: (15000000,)},
    ),
    (
        312850697,
        70,
        (31, 28, 26, 23, 19, 14, 7),
        (0, 5, 3),
        {
            8: (1, 7, 40, 200, 1000, 5000, 25000, 120000, 550000, 2400000, 11000000),
            9: (15000000,),
        },
    ),
    (
        206881940,
        61,
        (43, 40, 38, 34, 31, 26, 20, 13, 3),
        (24, 13, 9, 3),
        {9: (*STEPS, 6000000), 10: (6000000,)},
    ),
)
# Primary m,W,v,b; auxiliary m,W,v and one common cap or two separate caps.
SUPPORTS = (
    ((2330, 1628, 3109, 50), (18811, 13438, 25048, (2434, 1747))),
    ((2330, 2215, 4089, 47), (12155, 11787, 21495, (2060, 1709))),
    ((3200, 3776, 7367, 52), (70300, 82926, 163863, (12654, 10605))),
    ((2850, 3734, 8642, 67), (8000, 10600, 24662, (1248,))),
)


class Product(ci.Certificate):
    def __init__(self, index):
        self.index = index
        self.den = 2 ** (index + 1)
        self.k = sc.N // self.den
        self.D = self.k - 1
        (m, W, v, b), _ = SUPPORTS[index]
        self.primary = (m, W, v, PROFILES[index][1], b)
        self.first = first = cc.board(m, W, v, W // 4)
        z = first.count(v, W, W // 4)
        p = v * z - sum(first.count(t, W, W // 4) for t in range(v))
        first.audit.update(jets=z, moment=p, source_degree=v)
        target = self.D * p + sc.N * first.r
        self.L = target // (z - 1) + 1
        assert self.D * v < self.L and target + self.L < z * self.L

    def certify(self):
        A = PROFILES[self.index][0]
        m, W, v, caps = SUPPORTS[self.index][1]
        assert 1 <= len(caps) <= 2 and self.D * v <= m * A
        rows = []
        for j, cap in enumerate(caps, 1):
            self.aux = (m, W, v, cap)
            self.board = cc.board(*self.aux)
            self.moments = lru_cache(maxsize=1)(super().moments)
            group = j if len(caps) == 2 else None
            row = sc.certify(self, PROFILES, group=group)
            row.update(
                group=group,
                deletion_padding=sc.deletion_padding(PROFILES[self.index][4]),
            )
            rows.append(row)
        assert len({x["total_charge_ceiling"] for x in rows}) == 1
        union = sorted(
            (tuple(t["cut"]), t["gap"], t["excess"]) for x in rows for t in x["cuts"]
        )
        expected = sorted(
            (tuple(c[:4]), c[4], c[5]) for c in sc.cases(self.index, self.D, PROFILES)
        )
        assert union == expected
        return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    for index in range(len(PROFILES)):
        print(json.dumps(Product(index).certify()), flush=True)
