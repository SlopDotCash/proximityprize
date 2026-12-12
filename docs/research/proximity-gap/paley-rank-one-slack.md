# Quadratic rank-one rectangles with one degree to spare

Let $A,B$ be disjoint subsets of the projective line over $\mathbb F_p$, with
$p$ an odd prime, $|A|=a=m+1,\ |B|=b=n+1$ and $3\le m\le n$. Write $d=(p-1)/2$.
Assume the matrix $([v,u]^d)_{u\in A,v\in B}$ has rank one, where brackets
denote determinants of projective lifts. Equivalently, row and column signs
make the whole rectangle positive.

**Claim.** If $mn=d-2$ then $(p,m,n)$ is one of $(23,3,3),(29,3,4),(37,4,4)$.
Each triple gives exactly one orbit of ordered pairs under simultaneous
projectivity. Together with the [equality result](paley-rank-one-equality.md)
this gives
$$
                  (a-1)(b-1)\le (p-7)/2
$$
except at $(p,a,b)=(23,4,4),(29,4,5),(37,5,5),(73,6,8)$.

This is a written proof with exact integer computations. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneSlack.lean)
checks the two local identities used to deduce the third-order equation.
The [reproduction script](../../../scripts/probes/probe_paley_rank_one_slack.py)
checks the elimination and the orbits separately.

## Why use a root of the target locator?

At equality the two interpolation polynomials are pure powers. With one
degree to spare each gains a linear factor. Their roots give a natural
coordinate system, but the coefficient equations there can lose rank.
Instead, a sum over the target set guarantees a place where a particular
logarithmic derivative is nonzero. At that place two differential equations
and the original interpolation formula give three tests of the same local
coefficients. The incompatibility of these tests in the two orientations
will restrict the characteristic.

## Choosing coordinates

Assume $p=2mn+5$. In a chart with both sets finite let $P,Q$ be their
locators in order. As in the [two interpolation polynomials](paley-rank-one-equality.md#two-interpolation-polynomials),
choose weights $w_u$ making $w_u[v,u]^d$ independent of $u$ for each $v$.
Use the homogeneous form
$$
 H_A(Z)=\sum_{u\in A}
          \frac{w_u[Z,u]^{d+m-1}}{\prod_{x\in A\setminus\{u\}}[u,x]}.
$$
Under rescaling of a source lift by $\lambda$, multiply its weight by
$\lambda^{-d}$. Every term then scales by $\lambda^{-1}$. A common change
of basis also scales all terms by a common factor. The order of vanishing
at each $v\in B$ is exactly $m$ by partial fractions. Since $d+m-1=mb+1$,
$$
                   H_A=R Q^m,\qquad H_B=S P^n
$$
with linear forms $R,S$ whose roots avoid $B,A$ respectively.

For a finite $v\in B$ the coefficient comparison at orders $m+j$ and $m$
reads
$$
 [z^j]\frac{R(v+z)}{R(v)}
 \left(\frac{Q(v+z)}{zQ'(v)}\right)^m
 = c_j [z^j]\frac{P(v)}{P(v+z)},\qquad
 c_j=\frac{(3/2)_j}{(m+1)_j},\quad 0\le j\le5.                    \tag{1}
$$
Here the factorials rise. The binomial quotient gives $(-1)^jc_j$, and
expanding the reciprocal gives the other sign. This also works with a
source at infinity. Take $P(X)=\prod_{u\in A}[(X,1),u]$ with standard
lifts, so the infinite point contributes the factor $-1$. The infinite
summand in $H_A$ is constant in $X$, and each finite denominator is still
$P'(u)$. The partial fraction argument at orders $m+j$ is unchanged.

Put $L=m(m+1), V=n(n+1)$. If the residual roots coincide, send the common
root to infinity. The two versions of (1) at $j=1$ imply
$LPQ''+3P'Q'+VP''Q=0$ by evaluation at all the roots. Its leading
coefficient is $ab(2mn+3)=-2ab\ne0$. Hence we can arrange $R=1,S=X$ in
affine coordinates, absorbing constants. In particular $P(0)\ne0$ and
$\deg Q=b$. We allow $0\in B$ and $\infty\in A$.

## Global equations from local identities

The first two comparisons in each direction give
$$
\begin{aligned}
 E_2 &= X(LPQ''+3P'Q'+VP''Q)+2bP'Q=0,\\
 E_3 &= X^2(PQ'''+B_1P'Q''+C P''Q'+D P'''Q)+G(XP''-P')Q=0,\\
 B_1 &= \frac{3(7L+6)}{4L(m+2)},\qquad C=\frac{45}{4L(m+2)},\\
 D &= \frac{-5(2m-5)(13m+10)}{16m^3L(m+2)},\qquad
 G=\frac{15(2m-5)}{4m^3(m+2)} .
\end{aligned}                                                       \tag{2}
$$
To check this, at a root of $Q$ put $r=P'/P,\ s=P''/P,\ f=Q''/Q',\
g=Q'''/Q'$. Then
$$
   Lf+3r=0,\qquad
   4L(m+2)g+3m(m-1)(m+1)(m+2)f^2-90r^2+45s=0 .
$$
The first relation gives $E_2=0$ there and the pair gives
$g+B_1rf+Cs=0$ by `target` in Lean. At a finite root $u$ of $P$ swap
$P,Q$ in the definitions of $r,s,f,g$ and set $t=1/u$. The reverse
comparison has an extra factor $1+tz$ on the left, giving
$$
 Vf+3r+2bt=0,\qquad
 \frac{ng}6+\frac{n(n-1)f^2}{8}+\frac{ntf}2
 =\frac{15(r^2-s/2)}{4(n+1)(n+2)} .
$$
This proves $E_2=0$ at every finite root. Its degree is at most
$\deg P+\deg Q-1$, so it vanishes identically. Now differentiate $E_2/X$
at $u$ and divide by $P'Q$ to get
$$
 (L+3)s+(V+3)fr+Vg+2bt(f+r)-2bt^2=0 .
$$
The last three relations imply $B_1s+Cfr+Dg+G(tf-t^2)=0$ by `source`
in Lean, substituting $n=-5/(2m)$ and clearing denominators. This proves
$E_3=0$ by the same degree bound, including when $P$ loses a degree.

For $v\in B$ put $y_v=vP'(v)/P(v)$. Pairing the contributions from
$v,w$ and $w,v$ gives
$$
 \sum_{v\in B}y_v=-\frac L3\sum_{v\in B}v\frac{Q''(v)}{Q'(v)}
 =-\frac{L}{3}b(b-1)\ne0 .
$$
Choose $v$ with $y_v\ne0$. Inversion followed by exchange of the two sets
restores the same residual convention, so such a choice exists for either
ordering of $m,n$.

## Eliminating the coefficients

Dilate the chosen root to $1$, and normalize the transformed locators by
$P(1)=Q'(1)=1$. Write $p_i,q_i$ for their coefficients at $1+z$, and
$u_i$ for those of $1/P(1+z)$. Thus $p_1=y\ne0,\ q_0=0,\ q_1=1$.
Work over $\mathbb Q(x,y)$ with $m=x,\ n=-5/(2x)$. The comparison (1)
determines each new $q_{k+1}$ from $p_k$ and previous data by
$$
 u_k=-\sum_{i=1}^k p_i u_{k-i},\qquad
 xq_{k+1}=c_k u_k-\frac1k\sum_{i=1}^{k-1}((x+1)i-k)q_{i+1}c_{k-i}u_{k-i}.
$$
Indeed, for $F=Q(1+z)/z$, compare coefficients in $F(F^x)'=xF'F^x$.
In particular $q_2=-3y/(2L)$.

At $k=2,3,4,5$ take $[z^{k-1}]E_2$ and $[z^{k-2}]E_3$. Both are affine
in $p_k$ since $q_0=0$. Write them as $A_kp_k+F_k,\ J_kp_k+Z_k$.
Where $A_k$ is a unit use $p_k=-F_k/A_k$ to continue to the next order.
Let $d_k$ be the primitive numerator of $A_k$ for $k=2,3,4$. For $k\ge3$
let $S_k$ be the reduced integral numerator of $A_k Z_k-J_k F_k$ divided
by $y$. This division is exact and retains a necessary condition since
$y\ne0$. No division by $A_k$ is required to test $S_k$ itself.

Here are exact computation details. The script evaluates each affine pair
at $p_k=0,1$ to obtain its constants and slopes. It checks that denominators
at step $k$ involve only primes below $23$, $x$ through $x+5$, and the
earlier $d_i$. It checks the contents of the slopes used as divisors.
The bidegrees of $S_3,S_4,S_5$ are $(11,2),(21,3),(29,4)$. With
$T=d_2d_3$ put
$$
 W=x^2(x+1)^6(x+2)^2(x-1)^5(x-2)^5(2x-5)^2(4x+5)^2(2x+5).
$$
Exact division defines $K\in\mathbb Z[x]$ of degree $33$ by
$$
 \operatorname{Res}_y(S_3,S_4)=78732000\,WT^2K .
$$
All factors of $78732000\,W$ are units at either size since $p\ge23$
and $3\le m,n\le(p-5)/6$. If $T(m)\ne0$, both constraints apply at
one and the same $y$, so $K(m)=0$. Reversing gives $(TK)(m)=(TK)(n)=0$.

Write $U^*(x)=(2x)^{\deg U}U(-5/(2x))$, let $R_{35}=\operatorname{Res}_y(S_3,S_5)$
and write $[f,g]=|\operatorname{Res}_x(f,g)|$ in the next display. The
integer certificates are
$$
\begin{aligned}
 [T,T^*]&=2^{33}3^6 5^{50}7^3 11^2\cdot2851\cdot4093\cdot367789^2,\\
 \gcd([K,(TK)^*],[K,d_4 R_{35}])
 &=2^{1147}3^{239}5^{1119}7^{18}11^4\cdot23^5\cdot29^2\cdot37 .
\end{aligned}
$$
If $T$ vanishes at both sizes, $p$ divides the first line. For the three
possible primes the smaller divisors $m\ge3$ of $(p-5)/2$ are respectively
none, $4,7,14,28$ and $4,31,62,124$. The script checks that none is a
root of $T$ modulo its prime.

Otherwise take the orientation with $T(m)\ne0$. The size $m$ is a common
root of $K$ and $(TK)^*$. It also annihilates $d_4 R_{35}$, since whenever
$d_4(m)\ne0$ the fifth comparison applies at the same $y$. Thus $p$ divides
the second line. This leaves $23,29,37$, and factoring $(p-5)/2$ gives the
claimed sizes.

## Realization and orbit count

Send two distinct source points to $\infty,1$ and one target point to $0$.
Write $A=\{\infty\}\cup U^{-1}$ and $B=\{0\}\cup V$. Rank one becomes
$(1-uv)^d=1$ for all $u\in U,v\in V$. For each size-$m$ nonzero $U$
containing $1$, enumerate every size-$n$ subset of the common allowed
targets. The script compares the resulting **set of pairs** with the
images obtained from all choices of the three marked points of one
representative.

| $p$ | $U$ | $V$ | Normalized pairs |
|---:|---|---|---:|
| 23 | 1, 2, 11 | 6, 11, 22 | 24 |
| 29 | 1, 2, 11 | 5, 23, 25, 26 | 15 |
| 37 | 1, 2, 7, 18 | 4, 13, 17, 27 | 25 |

Run `uv run --no-project --with sympy python scripts/probes/probe_paley_rank_one_slack.py`
from the repository root.

The argument uses exact rank one to produce the two high powers in the
first place. A positive mean alone gives no such factorization here. The
classification leaves the unrestricted discrepancy problem open.
