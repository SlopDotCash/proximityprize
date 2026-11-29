"""Dense two-phase simplex in floating point (numpy), used only for screening;
every reported threshold is re-checked with the exact rational LP (exact_lp.py)."""
import numpy as np


def lp_max_float(c, A_ub, b_ub, A_eq, b_eq, tol=1e-9):
    c = np.asarray(c, float)
    A_ub = np.asarray(A_ub, float).reshape(-1, len(c)) if len(A_ub) else np.zeros((0, len(c)))
    A_eq = np.asarray(A_eq, float).reshape(-1, len(c)) if len(A_eq) else np.zeros((0, len(c)))
    b_ub = np.asarray(b_ub, float); b_eq = np.asarray(b_eq, float)
    nv = len(c); mu = A_ub.shape[0]; me = A_eq.shape[0]
    m = mu + me
    # rows: [A_ub | I_slack | art?] ; [A_eq | 0 | art]
    A = np.zeros((m, nv + mu))
    A[:mu, :nv] = A_ub; A[:mu, nv:] = np.eye(mu)
    A[mu:, :nv] = A_eq
    b = np.concatenate([b_ub, b_eq])
    neg = b < 0
    A[neg] *= -1; b[neg] *= -1
    # artificial for rows that are eq or flipped ub
    need = [i for i in range(m) if i >= mu or neg[i]]
    na = len(need)
    T = np.zeros((m + 1, nv + mu + na + 1))
    T[:m, :nv + mu] = A
    T[:m, -1] = b
    basis = []
    ai = 0
    for i in range(m):
        if i in need:
            T[i, nv + mu + ai] = 1.0
            basis.append(nv + mu + ai)
            ai += 1
        else:
            basis.append(nv + i)
    scale = max(1.0, np.abs(T).max())

    def run(obj_row, allowed):
        it = 0
        while True:
            it += 1
            if it > 5000:
                raise RuntimeError('simplex iteration limit')
            row = T[obj_row, :-1]
            cand = [j for j in allowed if row[j] < -tol * scale]
            if not cand:
                return 'optimal'
            enter = cand[0]
            col = T[:m, enter]
            mask = col > tol
            if not mask.any():
                return 'unbounded'
            ratios = np.full(m, np.inf)
            ratios[mask] = T[:m, -1][mask] / col[mask]
            rmin = ratios.min()
            ties = [i for i in range(m) if ratios[i] <= rmin + tol * max(1.0, abs(rmin))]
            leave = min(ties, key=lambda i: basis[i])
            piv = T[leave, enter]
            T[leave] /= piv
            for i in range(m + 1):
                if i != leave and abs(T[i, enter]) > 0:
                    T[i] -= T[i, enter] * T[leave]
            basis[leave] = enter

    if na:
        T[m, :] = 0
        T[m, nv + mu:nv + mu + na] = 1.0
        for i in range(m):
            if basis[i] >= nv + mu:
                T[m] -= T[i]
        run(m, list(range(nv + mu + na)))
        if T[m, -1] < -1e-6 * scale:
            return ('infeasible', None, None)
        for i in range(m):
            if basis[i] >= nv + mu:
                for j in range(nv + mu):
                    if abs(T[i, j]) > tol:
                        piv = T[i, j]; T[i] /= piv
                        for r in range(m + 1):
                            if r != i and abs(T[r, j]) > 0:
                                T[r] -= T[r, j] * T[i]
                        basis[i] = j
                        break
    T[m, :] = 0
    T[m, :nv] = -c
    for i in range(m):
        if abs(T[m, basis[i]]) > 0:
            T[m] -= T[m, basis[i]] * T[i]
    st = run(m, list(range(nv + mu)))
    if st == 'unbounded':
        return ('unbounded', None, None)
    x = np.zeros(nv)
    for i in range(m):
        if basis[i] < nv:
            x[basis[i]] = T[i, -1]
    return ('optimal', float(T[m, -1]), x)
