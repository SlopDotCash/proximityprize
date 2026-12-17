# Keeping the ordinary mean on a regular subrectangle

Let $K$ have $m$ rows, $n$ columns and entries of absolute value at most
one. Let $\delta>0$ be its absolute mean and choose $0<s<1$.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRegularCut.lean)
selects a nonempty rectangle $U\times V$ maximizing
$$
  \frac{|\sum_{U\times V} K|}{(|U||V|)^{1-s}}.
$$
It certifies comparison with the original score and both subrectangle
inequalities below, in unnormalized form. In particular the selection
needs no spectral rounding. The consequences for mean, size, individual
rows and operator norm here are written deductions.

Flip the sign of the kernel if necessary so the selected mean $d$ is
positive. Then
$$
 d\ge\delta,\qquad
 \frac{|U|}{m},\frac{|V|}{n}\ \ge\ \frac{|U||V|}{mn}
 \ \ge\ (\delta/d)^{1/s}.
$$
Indeed $d(|U||V|)^s\ge\delta(mn)^s$. On the selected rectangle
use uniform probability on each side, and write $H=K/d$.
For $X\subseteq U,Y\subseteq V$ of relative sizes $a,b$, put
$T(X,Y)=\mathbb E[1_X H 1_Y]$. Then
$$
 |T(X,Y)|\le(ab)^{1-s},\qquad |T(X,Y)-ab|\le 2s.
$$
The first claim is maximality. For the second, the tangent inequality
$w^{1-s}\le (1-s)w+s$ bounds the excess. Partition the complement of the cut
into two rectangles and apply the same upper bound to each to control
the deficit. Both signs of the original total are covered.

## Each row and column has the same preferred sign

The first estimate on the complement of any row set gives
$T(X,V)\ge1-(1-a)^{1-s}\ge(1-s)a$. Thus **every** row has mean
at least $(1-s)d$, as does every column. The mean of the entire
subrectangle and the signs of these means are unweighted. The orientation
is chosen after selection and can differ from the original one.

## A relative operator estimate

Here is a quantitative bound for signed test functions. For $0<s\le1/16$
and any real $f,g$ on the two selected sets,
$$
 \left|\mathbb E f(K-d)g\right|
 \le 1296 d s^{3/4}\|f\|_2\|g\|_2.
$$
The constant is loose. This estimate controls the leading singular vectors
as well as the singular values.

For $0\le w\le1$ one has
$w^{1-s}-w\le 6s w^{7/8}$, by the mean value theorem in the exponent
and $\sup_{0<w\le1}w^{1/16}\log(1/w)=16/e<6$.
The positive excess in any cut is thus at most $6s(ab)^{7/8}$.
For a negative excess, use the row lower bound on $X\times V$ and
the positive excess bound on $X\times(V\setminus Y)$. The deficit
is at most $sa+6s a^{7/8}$, and symmetrically at most $7s b^{7/8}$.
Consequently
$$
 |T(X,Y)-ab|\le
 \min\{7s(ab)^{7/16},2(ab)^{15/16}\}
 \le 8s^{3/4}(ab)^{9/16}.
$$
Here the second bound in the minimum follows directly from the power
estimate. Take the weighted geometric mean with weights $3/4,1/4$.
For $\|f\|_2=1$ the integral of
$\Pr(|f|>t)^{9/16}$ over positive $t$ is at most $1+8=9$ by Chebyshev.
In each layer the sum over the two signs costs at most $2^{7/16}$
times the unsigned mass to that exponent. Applying this on both
sides gives a factor $2^{7/8}$, so a valid explicit constant is
$8\cdot 2^{7/8}\cdot81<1296$.

## Implication for Paley discrepancy

On arbitrary Paley sets of size at least $p^\beta$ and bias
$\delta=p^{-o(1)}$, choose $s\to0$ with $\log(1/\delta)=o(s\log p)$.
The selected sides retain fractions $p^{-o(1)}$ of the original sizes.
The normalized kernel is within $o(d)$ in operator norm of the constant
$d$ on the selected rectangle. This would include the case of a large
all-positive cut. The [signed variational bound](paley-spectral-core.md)
and its [rounding proof](paley-covariance-rounding.md) give a different
tradeoff with explicit singular value ratio. The argument here holds
for all bounded matrices. A contradiction still requires information
about quadratic characters. The [modular examples](paley-modular-jets.md)
show one limitation of using only low-order moments to supply it.

The [cubic frequency test](paley-regular-residues.md) applies this
selection to quadratic characters. It predicts a common signed deviation
on a single column set for many individual rows.
