"""C_d(t, L) = #{x in N^d : sum x <= t, sum_i i x_i < L} for all t <= tmax, via Gaussian
binomials: #{sum x = t, sum i x_i = s} = [q^(s-t)] binom(t+d-1, d-1)_q."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: prefix_tables.py")

import numpy as np


class PrefixTable:
    def __init__(self, d, tmax):
        self.d, self.tmax = d, tmax
        S = d * tmax + 2
        self.S = S
        # G[j] = coefficients of binom(t + j - 1, j - 1)_q for the current t, j = 1..d
        G = [None] + [np.zeros(S, dtype=np.int64) for _ in range(d)]
        for j in range(1, d + 1):
            G[j][0] = 1  # t = 0: binom(j-1, j-1) = 1
        cum = np.zeros(S, dtype=np.int64)  # c_t(s) = sum_{t'<=t} e_{t'}(s)
        self.pre = np.zeros((tmax + 1, S + 1), dtype=np.int64)
        for t in range(tmax + 1):
            if t > 0:
                # G_1(t) = 1 ; G_j(t) = G_{j-1}(t) + q^(j-1) G_j(t-1)
                newG = [None, np.zeros(S, dtype=np.int64)]
                newG[1][0] = 1
                for j in range(2, d + 1):
                    g = newG[j - 1].copy()
                    g[j - 1:] += G[j][:S - (j - 1)]
                    newG.append(g)
                G = newG
            e = np.zeros(S, dtype=np.int64)
            e[t:] = G[d][:S - t]
            cum += e
            self.pre[t, 1:] = np.cumsum(cum)
        # pre[t, L] = #{weight < L} for L = 0..S

    def C(self, t, L):
        L = np.clip(L, 0, self.S)
        return self.pre[t, L]


if __name__ == "__main__":
    from hdcore import Cd, countBelow
    for d in [1, 2, 3, 4]:
        T = PrefixTable(d, 12)
        for t in range(13):
            for L in range(0, d * 12 + 5):
                assert int(T.C(t, L)) == Cd(d, t, L), (d, t, L)
    print("PrefixTable agrees with brute-force Cd for d=1..4")
