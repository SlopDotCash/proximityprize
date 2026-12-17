# Averaging the two halves of a locator

The [order-256 chord calculation](list-bls-chords.md) proves a
concentration theorem at one named prime. Is that result special to
a prime for which the discrete logarithms are accessible?

Here is a second argument. It needs no factorization of the field
order minus one. Instead of looking for short relations at a given
prime, count how often a large family of relations could be true.
A direct count of pairs of 33-subsets has too many pairs. Cutting
the locator in two **before** counting collisions changes the scale.
A common locator value makes a choice on one half prescribe a value
on the other. Each half now needs only its own collision count.

## Result

Take primes $p\ge p_{\rm BLS}$ with $2^{30}\mid p-1$. Use
$n=2^{30}=256h$, $k=32h$, and the BLS budget $B$ even for larger
primes. Consider [the two-word concentration condition](list-bls-chords.md#1-production-consequences)
at $34h$ hits. For each message we choose 33 quotient fibres with at
most $h/2$ total misses against the fixed reference word. The actual
received word is arbitrary. The following bounds count exceptional
**primes**, allowing all words, cosets and widths at each prime.

* Fewer than $2^{36}$ primes can have a sublist of more than $B$
  such messages.
* For the sublist restricted to one common product of the 33 labels,
  fewer than $2^{28}$ primes can have more than $B$ messages.

The first result permits all 256 product classes at once. At each
prime the product in the second result may be chosen adversarially.
The bounds hold without an upper cutoff on the primes. They do not
identify the exceptional primes. The [single-prime proof](list-bls-chords.md)
separately excludes BLS. As there, the remaining question is the
behaviour of arbitrary lists that do not satisfy the concentration
condition.

## 1. Split the circle into two colours

Let $U_t(p)$ be the largest number of $t$-subsets of
$\mu_{256}\setminus\{1\}$ with common product and common value of
$L_T(1)=\prod_{a\in T}(1-a)$. Rotating the sites covers every
nonzero evaluation at a quotient label. At each prime use all 128
choices of generator, splitting the exponent indices into
$A=\{1,\ldots,128\}$ and $C=\{129,\ldots,255\}$.

For colour $J$ and size $i$, let $E_{J,i}$ count ordered pairs of
$i$-subsets of that colour with equal product and equal value at one,
including identical pairs. For each size split $i,t-i$, a prescribed
full label pairs a bucket on one side with at most one bucket on
the other, by division in the group of pairs of nonzero field elements.
Cauchy–Schwarz on their populations gives
$$
 U_t(p)\le\sum_{i=0}^t\sqrt{E_{A,i} E_{C,t-i}}.
$$
This is true for every generator although the colours change. Average
over any $P$ primes and all their generators. Applying Cauchy–Schwarz
again bounds the average by the same expression with averaged energies.

## 2. The contribution already present in characteristic zero

Use $\zeta=\exp(2\pi i/256)$. Count all pairs with
$|L_T(1)|=|L_S(1)|$ before reduction. Their inverse-pair paths agree.
For completeness, the factorization in
[the chord argument](list-bls-chords.md#2-the-arithmetic-of-a-change-in-the-tree)
reduces equality to a product of odd-index chords $U_j$ with signed
integer exponents $b_j$ equal to one. Galois gives the same equality
at every primitive dyadic generator. Multiplying the identities at
$z,-z$ gives the identity at $z^2$, since $j$ is odd. This gets all
nontrivial dyadic roots and gives $4^{\sum b_j}=1$ at $z=-1$.
The symmetric exponent array on odd units thus satisfies the
[Franz independence lemma, Theorem 3.2](https://msp.org/agt/2006/6-3/agt-v6-n3-p19-s.pdf#page=8).
It follows that every $b_j=0$.

Each colour has exactly one site of each inverse pair. The first
colour has the extra singleton at exponent 128. On the tree write
$D_0(v)=[v=0]$, and recursively form polynomials
$$
 D_{d+1}(v)=\sum_{x,y=0}^1 z^{x+y}D_d(v-x+y)^2.
$$
This counts pairs with uniform path difference $v$, marking the sum
of both sizes. Upper bounds $H_{J,i}$ for equal complex pairs are
the coefficients of $z^{2i}$ in
$$
 H_C=D_7(0),\qquad
 H_A=(1+z^2)D_7(0)+2zD_7(2).
$$
The last term accounts for exactly one copy of the singleton, which
adds two to every path. Symmetry gives $D_7(2)=D_7(-2)$. We have
allowed unequal individual sizes summing to $2i$, which is safe for
an upper bound.

## 3. The cost of a new collision

Fix a colour $J$ of size $m$, and put $a=\binom mi$.
Partition its $i$-subsets by exponent sum modulo 256. Write $M$
for the largest bucket size. The exact recurrence for the histogram
adds a new exponent $j$ by adding the shifted size-$(i-1)$ row to
the size-$i$ row. Translating a whole interval preserves $M$.

For a pair from one bucket with nonzero
$\alpha=L_S(1)-L_T(1)$ in $\mathbb Z[\zeta]$, each prime-generator
incidence of a collision contributes one factor $p$ to the absolute
norm of $\alpha$. Indeed reduction diagonalizes multiplication by
$\alpha$ over the split prime into the 128 evaluations. If $e$ of
these vanish the integral matrix has nullity at least $e$ modulo
$p$, implying divisibility of its determinant by $p^e$ by integral
row reduction or Smith form. Since $p>2^{254}$, the number of
incidences is bounded by $\log_2|\operatorname{Norm}\alpha|/254$.

At a complex embedding put $X_S=\log_2|L_S(1)|$. Then
$$
 \log_2|\alpha|\le1+\tfrac12(X_S+X_T)+\tfrac12|X_S-X_T|.
$$
For equal pairs the left side is undefined. We only sum this inequality
over nonzero differences. The right side, **after averaging over
embeddings**, is nonnegative even for equal pairs, since each
individual locator is a nonzero algebraic integer and has absolute norm
at least one. We may therefore include every pair in each bucket.

Every embedding permutes the inverse pairs. The chord logarithms of
the colour retain the same multiset, since the two orientations have
equal magnitudes. Their sum is $\sigma=9/2$ for $A$ and $7/2$ for
$C$ by $\prod_{j=1}^{255}(1-\zeta^j)=256$ and the singleton of
magnitude two. The sum of their squares is at most 188, verified
below. The mean of $X_S$ on the $a$ subsets is $\mu=i\sigma/m$.
The variance is at most $188i(m-i)/(m(m-1))$ by sampling without
replacement. This follows by expanding the square after centring
each site's weight, with inclusion probabilities $i/m$ for one
site and $i(i-1)/(m(m-1))$ for a pair of different sites.

The constant term of the inequality costs at most $aM$ in total.
For the linear term use nonnegativity of each embedding-averaged
$X_S$ before replacing its bucket size by $M$. The cost is at most
$aM\mu$. For the last term, sort one bucket as $x_1\le\cdots\le x_b$.
Its half-sum of ordered absolute differences is
$\sum_{j=1}^b(2j-b-1)(x_j-\mu)$. The squared coefficients sum to
$b(b^2-1)/3$. Across all buckets this is at most $aM^2/3$.
By Cauchy–Schwarz the cost is at most
$aM\sqrt{\operatorname{Var}(X_S)/3}$.
Summing over the 128 embeddings and dividing by the $128P$
prime-generator pairs gives
$$
 \overline E_{J,i}\le H_{J,i}
 +\frac{aM}{254P}\left(
 1+\frac{i\sigma}{m}+
 \sqrt{\frac{188i(m-i)}{3m(m-1)}}\right).
$$

## 4. Exact arithmetic and use at physical sites

The [integer verifier](../../../scripts/probes/probe_list_anchor_energy.py)
bounds each $2\cos(2\pi j/256)$ using the signed square root of
$2+2\cos(4\pi j/256)$ with outward rounding on a $2^{-64}$ grid.
To bound $|\log_2|1-\zeta^j||$ by $b/1024$ it compares the 512th
power of the squared chord and of its reciprocal with $2^b$.
The resulting upper bound on the sum of squares for $A$ is
$196156334/1048576<188$. The verifier rounds the energy estimates
upward and takes integer upper bounds for the outer square roots.
It floors only after summing. In the table below that integer bounds
the **floor of the average**, which is enough for the contradiction.

| Number $P$ of primes | Size $t$ | Upper bound on floor of average $U_t$ |
|---:|---:|---:|
| $1$ | 34 | $146357922459938819750913096995230273650$ |
| $2^{70}$ | 68 | $135529836404860014734485457737436310068$ |

For the two-word concentration question use the **unrounded** average
when combining sizes. For a fixed product the rational reconstruction
has denominator degree at most $h/2$. Thus the actual list is bounded
by $nU_{33}(p)+(h/2)U_{32}(p)$, including the cancelled poles. The
degenerate one-message case also satisfies this inequality. Multiply
by 256 when pooling products. Section 1 and the arithmetic above
give the following strict bounds on the corresponding averages.

| $P$ | Product classes | Strict upper bound |
|---:|---:|---:|
| $2^{28}$ | 1 | $90820208580058596883963490061511514025$ |
| $2^{36}$ | 256 | $141317208982107159641099241578199636277$ |

If all $P$ primes admitted more than $B$ messages this would contradict
the average. This proves the stated exceptions result. Similarly the
size-68 calculation rules out a single over-budget label on all but
fewer than $2^{70}$ primes. The size-34 bound is included as a control.
At that size the [general packing bound](prescribed-product-list-thresholds.md)
is stronger.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListExceptionalPairs.lean)
checks the complementary energy inequality and general double-counting
lemmas for pairs with different exact labels. The algebraic norm argument,
variance bound, finite calculations and list statements are written
proofs with a reproducible arithmetic check.
