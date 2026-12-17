"""Small exact (Fraction) two-phase simplex, Bland's rule.

maximize c.x  subject to  A_ub x <= b_ub,  A_eq x = b_eq,  x >= 0.
Returns (status, value, x) with status in {'optimal','infeasible','unbounded'}.
Sizes used here are tiny (< 200 variables, < 60 rows), so exact arithmetic is fine.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: exact_lp.py")

from fractions import Fraction as Fr


def _pivot(T, basis, r, c):
    piv = T[r][c]
    row = [v / piv for v in T[r]]
    T[r] = row
    for i in range(len(T)):
        if i != r and T[i][c] != 0:
            f = T[i][c]
            Ti = T[i]
            T[i] = [a - f * b for a, b in zip(Ti, row)]
    basis[r] = c


def _simplex(T, basis, obj_row, allowed):
    """Run primal simplex on tableau T (last column = rhs), objective row index obj_row
    (row stores -c reduced costs, maximize).  allowed: set of columns allowed to enter."""
    m = len(T)
    ncol = len(T[0]) - 1
    while True:
        # Bland: smallest index with negative reduced cost
        enter = None
        for j in range(ncol):
            if j in allowed and T[obj_row][j] < 0:
                enter = j
                break
        if enter is None:
            return 'optimal'
        # ratio test
        best = None
        leave = None
        for i in range(m):
            if i == obj_row or i == obj_row - 1 and False:
                continue
            if i >= len(basis):
                continue
            a = T[i][enter]
            if a > 0:
                ratio = T[i][-1] / a
                if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                    best = ratio
                    leave = i
        if leave is None:
            return 'unbounded'
        _pivot(T, basis, leave, enter)


def lp_max(c, A_ub=(), b_ub=(), A_eq=(), b_eq=()):
    c = [Fr(v) for v in c]
    nv = len(c)
    rows = []
    rhs = []
    kinds = []
    for a, b in zip(A_ub, b_ub):
        rows.append([Fr(v) for v in a]); rhs.append(Fr(b)); kinds.append('ub')
    for a, b in zip(A_eq, b_eq):
        rows.append([Fr(v) for v in a]); rhs.append(Fr(b)); kinds.append('eq')
    m = len(rows)
    # columns: original nv, slacks for ub rows, artificials for rows needing them
    n_slack = sum(1 for k in kinds if k == 'ub')
    # build
    slack_idx = {}
    s = 0
    for i, k in enumerate(kinds):
        if k == 'ub':
            slack_idx[i] = nv + s
            s += 1
    art_needed = []
    for i in range(m):
        # make rhs >= 0
        if rhs[i] < 0:
            rows[i] = [-v for v in rows[i]]
            rhs[i] = -rhs[i]
            if kinds[i] == 'ub':
                kinds[i] = 'ub_neg'  # slack has coefficient -1 now
        if kinds[i] in ('eq', 'ub_neg'):
            art_needed.append(i)
    n_art = len(art_needed)
    ncol = nv + n_slack + n_art
    T = []
    basis = []
    art_col = {}
    for a_i, i in enumerate(art_needed):
        art_col[i] = nv + n_slack + a_i
    for i in range(m):
        row = rows[i] + [Fr(0)] * (n_slack + n_art) + [rhs[i]]
        if i in slack_idx:
            row[slack_idx[i]] = Fr(1) if kinds[i] == 'ub' else Fr(-1)
        if i in art_col:
            row[art_col[i]] = Fr(1)
            basis.append(art_col[i])
        else:
            basis.append(slack_idx[i])
        T.append(row)
    # phase 1: minimize sum of artificials == maximize -sum
    if n_art:
        obj = [Fr(0)] * (ncol + 1)
        for i in art_needed:
            obj[art_col[i]] = Fr(1)
        # make reduced costs consistent with basis
        for i in art_needed:
            obj = [a - b for a, b in zip(obj, T[i])]
        T.append(obj)
        st = _simplex(T, basis, len(T) - 1, set(range(ncol)))
        if T[-1][-1] != 0:
            return ('infeasible', None, None)
        T.pop()
        # drive artificials out of basis if possible
        for r in range(m):
            if basis[r] >= nv + n_slack:
                for j in range(nv + n_slack):
                    if T[r][j] != 0:
                        _pivot(T, basis, r, j)
                        break
    allowed = set(range(nv + n_slack))
    obj = [-v for v in c] + [Fr(0)] * (n_slack + n_art) + [Fr(0)]
    for r in range(m):
        b = basis[r]
        if obj[b] != 0:
            f = obj[b]
            obj = [a - f * v for a, v in zip(obj, T[r])]
    T.append(obj)
    st = _simplex(T, basis, len(T) - 1, allowed)
    if st == 'unbounded':
        return ('unbounded', None, None)
    x = [Fr(0)] * nv
    for r in range(m):
        if basis[r] < nv:
            x[basis[r]] = T[r][-1]
    return ('optimal', T[-1][-1], x)


if __name__ == '__main__':
    # tiny self test: max x+y, x+2y<=4, 3x+y<=6 -> x=8/5,y=6/5, value 14/5
    print(lp_max([1, 1], [[1, 2], [3, 1]], [4, 6]))
    # with equality: max x, x+y=3, y>=1 -> -y<=-1
    print(lp_max([1, 0], [[0, -1]], [-1], [[1, 1]], [3]))
