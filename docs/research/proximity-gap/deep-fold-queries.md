# Fewer random bits for chained queries

The terminal queries of the [interactive ListFold tests](deep-listfold.md)
can use a fixed number of bits, with no change to the upper bound on
the probability of avoiding a spoiled site. At half rate on the larger
radius, stratification reduces 6,450 bits to **4,591** at 215 queries.
A walk uses **2,688** bits at 236 queries. These are bits **after the
transcript**. The [field draws at the folds](deep-power-sums.md) have
a separate cost.

The idea from [Block, Geren and Soni, p. 23](https://opencryptology.org/2026/2433.pdf#page=23)
is to permute the encoding columns before reasoning about what the
verifier needs to read. We use a common ordering of all the RS layers.
The samplers, error bounds and finite costs below are our application.
Each row is an interactive variant with fixed oracle words before the
queries. The result does not apply to ordinary prize tests or to
Fiat–Shamir.

## Querying a pair once

Write $N=2^{30}$, $M=N/2$, and number the grid by exponents of a
generator. Use bit reversal at each layer with the appropriate bit
length. The exponents $j$ and $j+N/2$ are adjacent after reversal and
share a lower coordinate after squaring. With $a$ folds, pair $p$
reads positions $2(p\mathbin{\gg}i)$ and $2(p\mathbin{\gg}i)+1$
at level $0\le i<a$ and position $p\mathbin{\gg}(a-1)$ at the base.
Adjacent levels can reuse the matching entry. The whole base word
still has to pass its codeword and running-claim checks.

The spoiled set $U$ starts empty. Each failed transition adds every
top index over one **lower** site. Those indices are a union of top
pairs. The earlier argument on [spoiled distances](deep-listfold.md#exact-lifting-through-the-chain)
did not need this extra property. It is available for the terminal
query, because the base word has already been checked. For closed
error radius $e$, if $|U|>e$, at most $G=\lfloor(N-e-1)/2\rfloor$
good pairs remain. For every fixed such set the target is
$T=(1-e/N)^t$, the old query term for $t$ independent indices.
There is no averaging over words or transcripts.

### Fixed bits

For each uniform experiment with $S$ possibilities, decode a $B$-bit
integer using successive divisions in the indicated radices. Ignore
the high quotient. A tuple has at most $\lceil 2^B/S\rceil$
preimages. For an ideal success bound $P$, accept the bit count only if
$$
 P S\lceil 2^B/S\rceil \le T 2^B .
$$
Thus there is no variable-time rejection requirement or hidden uniform
sampling assumption. A high quotient need not be independent of the tuple.

### One sample per stratum

Let $b(s,t)$ be the product of $t$ nonnegative integers summing to $s$
and differing by at most one. Split $M$ into balanced contiguous groups
and choose one index per group. Then $S=b(M,t)$. If the good counts in
two groups differ by at least two, moving a unit towards equality
cannot decrease their product. Dropping individual capacity constraints
therefore gives $P\le b(G,t)/S$. The resulting tables use the original
query count. Independent sampling of pairs would cost $29t$ bits.

### A walk on the 29-bit cube

Start at one uniform pair. Each further query XORs in a fresh increment.
For degree $m$, set $q=2^m$, $r=\lceil29/m\rceil$. In the binary field
use the first monic irreducible polynomial in increasing coefficient
bit order. Take the first 29 little-endian bits of
$$
 y(1,x,x^2,\ldots,x^{r-1}),\qquad
 x\in\mathbb F_q,\quad y\in\mathbb F_q^\times.
$$
In the projective version also allow $x=\infty$, giving
$y(0,\ldots,0,1)$. Write $h=q$ or $q+1$ for the number of directions.

For a nonzero binary character, append zero bits to its mask to fill
the last block. Each block functional has the form $v\mapsto \ell(cv)$
for a fixed nonzero binary linear functional $\ell$ and a unique
$c\in\mathbb F_q$. Indeed distinct coefficients give distinct maps by
invertibility of nonzero scalars, and there are $q$ maps. Thus the sign
is $(-1)^{\ell(yP(x))}$ for a nonzero polynomial of degree at most
$r-1$. At infinity evaluate the top coefficient. At most $r-1$
directions give zero, including infinity when the degree drops.
On every other direction the sum of the signs over nonzero $y$ is
$-1$. Translation averaging is diagonal in these characters, so every
nonconstant eigenvalue is at most
$$
 \lambda=\frac{q(r-1)-h}{h(q-1)} .
$$

Let $\alpha=G/M$ and restrict the transition matrix to the actual
good set by zeroing rows and columns outside it. For a vector supported
there, at most an $\alpha$ fraction of its squared norm projects onto
the constants, by Cauchy. Its Rayleigh quotient is at most
$c=\alpha+(1-\alpha)\lambda$. Entrywise nonnegativity bounds the
absolute quadratic form by the form evaluated on the vector of absolute
values. Hence the restricted operator norm is at most $c$. Applying
these norm bounds successively between the two good-set indicators gives
$$
 P\le\alpha\prod_{i=1}^{L-1} c_i,\qquad
 S=M\prod_{i=1}^{L-1} h_i(q_i-1).
$$
This works for different step degrees and a fixed, arbitrary good set.
It does not assume that repeated queries are independent.

## Eight replayable choices

The first four rows use the [pinned errors](pinned-list-floors.md).
The last four use the [weighted radii](deep-weighted-stages.md).
Walk entries give $(B,L,m,u)$. Of $L-1$ steps, the last $u$ use
degree $m+1$ and the others degree $m$. Both walk columns use
projective directions. The first permits up to 10% more checks, the
last up to twice the baseline. The search tries $4\le m\le13$.
No claim of optimality across samplers is intended.

| Rate | Errors | $t$ | Original bits | Stratum bits | Walk +10% | Walk up to $2t$ |
|---|---:|---:|---:|---:|---|---|
| 1/2 | 347,262,783 | 229 | 6,870 | 4,864 | 2862, 251, 5, 164 | 2710, 269, 4, 267 |
| 1/4 | 594,075,856 | 111 | 3,330 | 2,481 | 1439, 122, 5, 98 | 1371, 135, 4, 134 |
| 1/8 | 756,446,318 | 74 | 2,220 | 1,707 | 992, 81, 5, 80 | 961, 94, 4, 93 |
| 1/16 | 862,745,373 | 55 | 1,650 | 1,294 | 795, 60, 6, 27 | 755, 72, 5, 7 |
| 1/2 | 363,809,575 | 215 | 6,450 | 4,591 | 2688, 236, 5, 153 | 2550, 253, 4, 252 |
| 1/4 | 617,298,668 | 104 | 3,120 | 2,340 | 1355, 114, 5, 96 | 1291, 127, 4, 126 |
| 1/8 | 779,951,703 | 69 | 2,070 | 1,601 | 954, 75, 6, 16 | 905, 88, 5, 2 |
| 1/16 | 883,356,610 | 52 | 1,560 | 1,230 | 757, 57, 6, 26 | 723, 59, 5, 56 |

## Why ordinary symbols need a worst-case set bound

[Cakan, Lemma 22 and pp. 105–106](https://opencryptology.org/2026/2958.pdf#page=105)
uses expansion of multiplicity-code symbols, counting distinct
coordinate and symbol pairs before restricting to part of the domain.
Care is needed when dropping the derivative coordinates.

Fix $d=k-1$ arbitrary sites in the ordinary grid, take their monic
vanisher $D$ and use $w$ distinct messages $A+\lambda D$, $\deg A<k$.
On any subset $J$ their distinct coordinate and symbol pairs number
$$
 |J|w-(w-1)|J\cap Z(D)|.
$$
The entire deficit $d(w-1)$ can be placed on the chosen sites.
On those sites the derivative separates the messages since $D$ has
simple roots. In particular, the same expansion need not survive
projection to a scalar. This example concerns projections of expansion
guarantees. It gives no claim that all the messages are simultaneously
in a short-radius list. The sampler proof works for arbitrary good
sets and uses no such expansion hypothesis.

## Verification

~~~sh
python3 -B scripts/probes/probe_deep_fold_queries.py
~~~

The [implementation](../../../scripts/probes/probe_deep_fold_queries.py)
uses exact rational comparisons, including the last modulo correction.
It checks every one of 256 good sets on the three-bit cube against
1,152 affine walks, 1,800 projective walks and 18 stratified choices
per set. It evaluates all nontrivial character sums in three small
models, checks sibling indexing and runs the pencil example for all
$2\le w\le17$ on 16 sites over $\mathbb F_{17}$. The spectral argument
and the reduction to the earlier interactive tests are written proofs.
