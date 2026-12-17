# A sublist with simultaneous separation of every pair

Consider a list of at least $154095187621958656428822154526901524485$
messages with **722,000,000** joint hits each on one received word. Use
$n=2^{30}$ sites, $k=2^{29}$, any injective grid over a prime field of
characteristic at least the BLS scalar prime, and any positive width.

There is a sublist of at least **300,395,703,530,734,935,401** messages
with the following property. Choose any two different unordered pairs in
it, even pairs sharing a message. On at least **3,787,501 sites** both
members of the first pair hit the received word and the members of the
second pair disagree with each other. The same holds with the roles
reversed. Every pair of the sublist is retained, whereas the
[earlier packing](list-root-cover.md) selected individual edges.

One consequence is algebraic. Among the retained words, suppose
$$
 P(x)(f(x)-g(x))=r_x(h(x)-i(x))
$$
at every grid point, with $f\ne g$, $h\ne i$ and arbitrary scalars $r_x$.
If $P$ is nonzero of degree at most $3,787,500$, then the unordered
pairs must coincide. Otherwise the sites where $h,i$ hit and $f,g$
differ give too many roots of $P$. This applies to all coordinates
together. It excludes low-degree polynomial ratios between differences
even if the denominator on the right is unrestricted.

The [Lean alternative and multiplier theorem](../../../ArkLib/Research/ProximityGap/Frontier/ListSeparated.lean)
separate the proof into a combinatorial theorem and one exceptional
population. The argument below bounding that population uses written
geometry. The resulting necessary condition applies to putative failure
at 351,741,824 errors. The existence of such large separated lists
remains open.

## The exceptional population

Let $D=k-1$, $A=722000000$, $e=3787500$ and $S$ be any half of the
grid. Call a word exceptional if at most $(n/2+e)/2$ of its hits
are outside $S$. The [two-level interpolation argument](list-root-cover.md)
works directly on those words. Take orders 695 inside and 448 outside,
total degree 811 and derivative degree 163. The weighted hit total is
at least $T=435018686118$. The two local ranks are at most
31,832,564 and 11,963,390. Counting the monomials below degree $T$
leaves a surplus of 64,557,594,352. Even charging the derivative variable
degree $D$ and retaining negative summands leaves 1,634,088,128.

The [normalized curve bound](first-order-normalized-curve.md) with
truncation length $T+1$ and ordinary score $A$ limits the population to
$$
 B=\left\lfloor 2bv-v^2+b+D(4bv-2b-2v^2)
         +\frac{v(n-D)}{A-D}\right\rfloor
   =254483254504032 ,
 \qquad b=811,\quad v=163.
$$
Run `python3 -B scripts/probes/probe_list_separated.py` to check
the ranks, both column counts, the characteristic, the population
and the deletion budget.

## From a local count to one sublist

For each ordered pair $a,b$ of distinct words extend its agreement set
$Z(a,b)$ to a half-grid $S$. This is possible since $|Z(a,b)|\le D$.
An offending pair $c,d$ has at most $e$ joint hits outside $Z(a,b)$.
In particular the total hits of $c,d$ outside $S$ are at most $n/2+e$.
One endpoint must be exceptional. Each such endpoint has at most one
partner, because two partners would have joint hits with it covered
by $n/2+2e=544445912$ sites, below the
[adjacent bound](list-pair-projection.md) of $3A-n-D=555387265$.
This [matching argument](../../../ArkLib/Research/ProximityGap/Frontier/ListPairMatching.lean)
counts both orientations, hence at most $2B$ ordered partners.
It also excludes a different offending pair sharing either $a$ or $b$,
since $a,b$ themselves satisfy the same outside bound.

## Four orderings and two integer degree thresholds

On $L$ messages the count above gives at most $2BL^2$ ordered
witnesses. Swapping the first two words preserves their agreement set.
Swapping the last two preserves their joint hits. Since the words are
distinct, every forbidden four-set accounts for at least four ordered
witnesses. This gives at most $BL^2/2$ forbidden sets without assuming
that a violation in one direction implies the reverse.

[Delete a vertex of maximum degree](../../../ArkLib/Research/ProximityGap/Frontier/ListFourDeletion.lean)
until $m=519202450546949271063$ messages remain. At size $z$ each
deletion removes at least the fraction $4/z$ of the remaining
obstructions, so their count divided by $z^4$ never increases.
At size $m$ the edge count is at most $Bm^4/(2L^2)$, which is at most
$b=389401837910211953297$.

Write $v$ and $h$ for the current vertex and edge counts. While
$4h>2v$, a vertex has degree at least three. Deleting it cannot
decrease $3v-h$. At the stopping time $2h\\le v$, so
$5(2v-h)\\ge 3(3v-h)$. Next, while $4h>v$, a vertex has degree at
least two. Deleting it cannot decrease $2v-h$. At the second stopping
time $7(v-h)\\ge 3(2v-h)$. Removing at most one vertex per remaining
edge leaves a sublist $T$ with
$$
 35|T|\\ge 9(3m-b),\\qquad |T|\\ge 300395703530734935401>2^{68}.
$$

The [Lean reduction](../../../ArkLib/Research/ProximityGap/Frontier/ListSeparated.lean)
proves the fourfold count, the sublist conclusion and the polynomial
consequence. Its theorem `half_rate_strong_alternative` leaves the
exceptional population bound as the alternative. The normalized curve
argument above rules it out in the written proof. The earlier
$169\\cdot10^{18}$ conclusion remains available. This result constrains
the structure of a hypothetical large list at 722 million hits. It
does not exclude that list.
