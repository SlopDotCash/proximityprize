# Exceptional poles for projective differences

Fix $\sigma>0$. Let $A,B$ be disjoint $N$-sets in the projective line over
an odd prime field with $N\le p^{1/2-\sigma}$. For each pole $t$ outside
$A\cup B$, choose a projectivity $f_t$ sending $t$ to infinity. Write
$$
   Y_t(a,b)=f_t(b)-f_t(a),\qquad
   S_6(t)=\sum_\psi |E_{A\times B}\psi(Y_t(a,b))|^6 .
$$
Changing the choice of $f_t$ scales the differences by a common factor,
leaving the sum over all multiplicative characters unchanged.

There are constants $c,C>0$ depending only on $\sigma$ such that for
$N^{-c}\le\eta\le1$ and sufficiently large $N$,
$$
 \#\{t:S_6(t)\ge\eta(p-1)/N^2\}
    \ll_\sigma (\eta^{-1}\log(2N))^C (N^{1/3}+N^3/p).
$$
Thus every prescribed family of $N$ distinct admissible poles saves a power
of $N$ on average relative to $(p-1)/N^2$. Take $\eta=N^{-\delta}$ for
small fixed $\delta$ and use the [uniform bound](paley-product-upper.md)
at exceptional poles. This also works for any family of size at least
$N^\epsilon(N^{1/3}+N^3/p)$ for fixed $\epsilon>0$. This is a written
estimate. One quadratic coefficient of size one would contribute one,
below the threshold tested here.

## A common chart

Write $L=N^2$, $K=2\eta^{-1}\log(2N)$, and call a set of edges dense
if its size is at least $L/K^{O(1)}$. Choose $c$ small enough that the
fixed powers of $K$ below are small compared with both $N$ and $p/N^2$.

For each of the $M$ exceptional poles the [inverse estimate](paley-sixth-inverse.md)
gives a dense $W_t\subseteq A\times B$ on which $Y_t$ is in a nonzero set
$X_t$ with $L/K^{O(1)}\le |X_t|\le |X_t/X_t|\le K^{O(1)} L$.
Every fixed product of $X_t$ and its inverse has size at most $K^{O(1)}L$
by [Plünnecke–Ruzsa](https://arxiv.org/pdf/1101.3507#page=2).

Unless $M\le K^{O(1)}$, there is a pole $u$ with at least $M/K^{O(1)}$
other poles $t$ for which $W_u\cap W_t$ is dense. Indeed at minimum
density $\rho$ the total ordered overlap is at least $\rho^2M^2L$ by
Cauchy. Discard the diagonal and overlaps below $\rho^2 L/4$.
Use the chart at $u$, relabelling coordinates and absorbing scalar factors
in the sets. Every common edge satisfies
$$
 b-a\in X_u,\qquad (b-a)/((a-t)(b-t))\in X_t .
$$

For each such $t$, the two sets $D_u=(X_u/X_u)^2$ and $D_t=(X_t/X_t)^2$
have at least $L/K^{O(1)}$ common elements, where squares mean product
sets. Indeed a dense graph has at least $N^4/K^{O(1)}$ ordered four-cycles
with four distinct vertices by Cauchy on column degrees and then on row
codegrees, discarding at most $2N^3$ degeneracies. In the intersection
graph every cycle gives the same label
$$
     \frac{(b-a)(b'-a')}{(b-a')(b'-a)}
$$
in both charts. Pin one row $a$ with at least $N^3/K^{O(1)}$ cycles and
send it to infinity. These labels are ratios of triples of distinct
points of a set of size $2N-1\le\sqrt p$. By the
[triple collision estimate](paley-ratio-dispersion.md) their squared
multiplicities sum to $O(N^4\log(2N))$. Cauchy proves the claim.

Put $D=D_u\cap D_t$ and $J=X_u/X_t$. Then
$$
 |J X_u|\le |X_u^2/D|\,|D/X_t|/|D|\le K^{O(1)}L .
$$
Choose one representation of each element as $x/y$ and count the
different pairs $(x/d,d/y)$ as $d$ runs through $D$. Thus a maximal
disjoint family of $zX_u$ with $z\in J$ has at most $K^{O(1)}$ members.
It covers $J$ after replacing $X_u$ by the fixed set $H=X_u/X_u$.

Consequently on a dense subgraph $(a-t)(b-t)\in z_t H$ for one translate.
Choose an edge $(a_0,b_0)$ in many four-cycles. For its dense set of
opposite edges the other two sides give
$$
 a-t\in z_t H/(b_0-t),\qquad b-t\in z_t H/(a_0-t),\qquad b-a\in X_u .
$$
Fixed products of these sets and their inverses have size at most
$K^{O(1)}L$ by the single-set bound at $u$. Apply the
[double-pole estimate](paley-double-pole.md), using $-X_u$ for the
difference set there. If more than $N$ poles remain, applying it to
any $N$ of them gives a bound strictly smaller than $N$ by the choice
of $c$. It therefore applies to the entire remaining family. Recovering
the original $M$ costs only another fixed power of $K$.
