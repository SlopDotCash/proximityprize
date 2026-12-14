# Two ways to count regular solutions at 723 million agreements

Work over the packed field of [the primary reduction](primary-below-half.md),
on any injective grid of $n=2^{30}$ sites over a prime field with
$p\ge P_{\rm BLS}$, at any positive interleaving width. Use
$D=2^{29}-1$, a single centre and $A=723000000$.
Suppose the irreducible fourth-order equation $H$ has last degree $q$,
derivative weight $w$, total jet degree $d$ and discounted degree
$\Delta$ with $\Delta+4<p$. Count trajectories $f$ of degree at
most $D$ on which the separant is nonzero, with at least $A$ hits.
For each marking $I$ of $A$ hits the excess
$\sum_{a\in I}g_a-\Delta$ is at most $\gamma=A-D+4=186129093$.

We give proper sections and exception counts for the following
ranges, with no restriction on the grade beyond the degree.
The [arithmetic verifier](../../../scripts/probes/fourth_order_lists/terminal_below_half.py)
uses rational inequalities and integer counts.

| $q$ | $w$ | $d$ | Aggregate section caps | Exceptions |
|---:|---:|---:|---:|---:|
| 2 | 8 | 12–20 | $(107584,58496)$ | 18 |
| 1 | 9 | 11–17 | $(6897440,3748800)$ | 14 |
| 2 | 9 | 11–17 | $(690176,368640)$ | 14 |
| 1 | 10 | 8–11 | $(6897440,3748800)$ | 14 |

## A fourth interval removes a hypothesis

In the first row, take any $A'=722000000$ hits per word, fixed
throughout, and write $E'$ for their excess. Then $E'\le185129093$
by the same separant calculation. The coefficient $B=[Y_4^2]H$
lies in $F[X,Y_0]$, is nonzero, has ordinate degree at most 18
and height at most $\Delta-2(D-4)$. Remove at most 18 polynomial
roots. For $E'\ge93000000$ apply the
[squarefree layer comparison](squarefree-layers-half.md#interpolation-by-excess-interval)
with $q=2$. It uses only the indicated height, nonvanishing,
$12\le d\le20$ and the excess interval. In particular its lower
bound on excess is imposed on this part of the population only.

On the other words use the same bounded support
$(m,W,v,c,C)=(20000,14624,26896,2203,94275)$ at uniform order.
At quotient step $i$ the strict cutoff
$mA'-i(\Delta+93000000)$ suffices since $E'\le93000000$.
With monomial count $Z$, total degree sum $P$, weight sum $U$
and triangular rank $R$ as in the layer comparison, let $\mathcal M$
sum the counts for all positive shifts by $(12,8,2,36)$ in degree,
weight, last degree and grade. Then
$$
 2\mathcal M=966822676388414816576,\qquad
 \left\lfloor\frac{mA' Z-DP+U-nR-93000000\mathcal M}{mZ}
 \right\rfloor=13388.
$$
This gives another proper equation even for arbitrarily small $E'$.
The other three floors are $13109,26356,68167$. Four equations in
all give caps $(4v,4W)$. This proof of the first row actually works
with $A'$ hits.

## The same moment estimates at two weights

In the other rows set $e=\Delta-dD+w\ge0$ and $E_0=610000000$.
Handle $e\ge(17-d)D+E_0$ separately by the last column of the
interpolation calculation below. Otherwise a word is tight if it
has a marking with excess at least $\gamma-U$. Choose such a marking
for each tight word. The values of $U$ and the moment threshold $Q$
are as follows.

| $w$ | $d$ | $U$ | $Q$ | Rows | Least margin divided by $10^{10}$, floored |
|---:|---:|---:|---:|---:|---:|
| 9 | 11–13 | 45000000 | .45550 | 106 | 13845544 |
| 9 | 14–17 | 12500000 | .45400 | 321 | 429929 |
| 10 | 8–11 | 45000000 | .45550 | 57 | 64470923 |

Take a shortest positive-slot monomial of weight $w$, length $r$,
with nonzero coefficient $B(X,Y_0)$. Then $3\le r\le w$.
Remove the roots of $B(X,f)$, at most $d-r\le14$ distinct words.
We claim that every distribution on the remaining tight words has
$\sum p_a^2>nQ$, where $p_a$ is the probability of marking site $a$.

For weight nine use the [two last-degree argument](nine-both-half.md#one-coefficient-test-for-both-last-degrees).
For weight ten, $q=1$, the same length bands $L_r$ work through
$r=9$. Append
$$
 L_{10}=(10,5,3,2,2,1,1,1,1,1).
$$
Indeed take a term $T^u(Y_0-y_a)^j$ of $B$. If
$g_a>j+r+u-L_r(u)$, the [translated block](leading-misses.md#a-weight-layer-of-the-last-coefficient)
of degree $j+r$ and weight less parameter exponent $10-u$
has $V$-weights at least $11-L_r(u)$. For $0\le u<r$, expand all
columns of these weights up to ten with last exponent at most one,
setting $V_0=h_0=1$. This last cap is preserved by the triangular
substitution. The $h$-rows of weights below $10-u$ and weight ten
of length below $r$ vanish. The verifier checks that they span
the weight-ten rows of length $r$ in all 52 tests. As before the
pivots have absolute numerator and denominator below $2^{200}$.
For $u\ge r$ take $L_r(u)=0$ and use the weight cap directly.

The rest of the [local inequalities](nine-both-half.md#rechecking-the-dual-inequalities)
depend on the bands, multiplicity partition and length. For weight
ten with $r\le9$ use exactly the weight-nine rows with
$r+m_*\le11$, where $m_*$ is the retained degree. At length ten
only the empty partition remains after deleting degree-one groups.
Use the length-nine empty row adding $M=10^{10}$ to its signed
linear coefficient. The verifier checks all 149 local states for
this extra row. The pair bounds are unchanged.

For clarity, with $j=r+m_*$ the required contact after removal of
degree-one groups is at least
$(j-1)D+A+4-w-U+T$ in the notation of that argument, with
$T\le(17-j)D+E_0$. Indeed the height bound on $B$ is
$\Delta-rD+w=(d-r)D+e$. If $\sum p_a^2\le nQ$, the same dual
summation therefore requires
$$
 M((j-1)D+A+4-w-U)-C-sA-bnQ-z((17-j)D+E_0)\le0,
$$
where $C$ sums the constant, pair and evaluation costs,
$s,b$ are the linear and quadratic coefficients and $z$ the excess
price. All terms on the left are checked using the actual weight.
The positive minima in the table prove the claim.

## Converting the moment bound to proper sections

Use the [same two supports and scales](nine-both-half.md#ordinary-and-weighted-cuts)
as at 723,050,000 agreements, indexed by $q$. At the left endpoint
$d_0$ of each degree range above, subtract shifts $(d_0,w,q,3d_0)$.
In the high-$e$ case $\Delta+w\ge17D+E_0$, giving relative excess
at least $(17-d_0)D+E_0$. Use the full width loss with this lower
bound and uniform orders. In the other cases take relative excess
lower bound zero. Use allowance $\gamma-U$ and uniform orders on
non-tight words. For tight words use $\gamma$ and the weighted
cutoff with variance $Q-(A/n)^2\in(0,1/400)$ and scale
$\ell=2038844$ or $204843$ for $q=1$ or $2$. These are the
floors of the net surpluses divided by $mZ$.

| $q$ | $w$ | $d_0$ | Non-tight | Tight | High $e$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 9 | 11 | 396441 | 626571 | 3871 |
| 1 | 9 | 14 | 26022 | 110432 | 6906 |
| 2 | 9 | 11 | 417955 | 691347 | 21332 |
| 2 | 9 | 14 | 59755 | 152089 | 24045 |
| 1 | 10 | 8 | 501096 | 764245 | 184886 |

The high-$e$ alternative is fixed by the equation. Thus at most two
sections are used, proving the aggregate caps.

    python3 -B scripts/probes/fourth_order_lists/terminal_below_half.py
