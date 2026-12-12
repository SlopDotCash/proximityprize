# The four-challenge budget on every smooth prize domain

At tolerance $2^{-128}$, put $B=\lfloor q/2^{128}\rfloor$. On every
smooth domain of length $n\ge16$ at each of the four prize rates and
every positive width, **if $0\le B\le4$ the first failing integer error
count is exactly $B$**. Equivalently the safe nonnegative relative radii
are precisely those with $\delta<B/n$. In particular when $B=0$
there are no safe nonnegative radii.

The only positive-budget case here outside the
[granularity ladder](../../../ArkLib/Data/CodingTheory/ProximityGap/GranularityLadderRS.lean)
is $B=4,n=16,k=8$. The new step is a written proof with an
[exhaustive integer verifier](../../../scripts/probes/probe_sixteen_mca_cubics.py).
It is not yet an end-to-end Lean theorem.

## Why dimension eight is special

At $e$ errors, three error vectors use at most $3e$ sites. If this is
less than the minimum distance, a dependence among their syndromes
lifts to a genuine linear dependence. Here the minimum distance is
exactly **nine**, so a dependence can fail to lift, but only when the
three supports are disjoint triples. A fourth support then supplies
a second test on a three-dimensional coordinate space. This forces
the same polynomial pencil through all the supports. In contrast to
the [large half-rate reconstruction](mca-apolar-reconstruction.md),
the pencil here has degree three and can be classified for every
characteristic.

In fact the maximum number of bad scalars at three errors on a smooth
16-site half-rate code is
$$
             \begin{cases}
             5 & \operatorname{char}F=17\text{ or }31,\\
             4 & \text{otherwise}.
             \end{cases}
$$

## From five hits to a cubic pencil

Scaling a multiplicative coset preserves degrees and all agreements, so
take $H=\mu_{16}$. Use syndrome coordinates $0,\dots,7$ with columns
$h_x=(1,x,\dots,x^7)$. Equivalently weight each entry of a row by
$1/V'(x)$ first, with $V=X^{16}-1$. Lagrange interpolation gives zero
moments on degree-below-eight codewords, and any eight columns are
independent. Thus this map has exactly the specified code as kernel.

For a bad scalar and a witnessing agreement set the folded syndrome
is in the span of the omitted columns and the direction is outside
that span. If the two row syndromes are dependent, at most one scalar
can be bad, since every nonzero multiple of the direction explains
the direction on the same sites, and a zero direction never works.
Otherwise distinct scalars give projectively distinct hits. They have
unique error lifts $u_i$ using at most three sites.

Suppose five hits occur. If all the $u_i$ span a plane, the syndrome
map is injective on that plane. Every active coordinate is nonzero
on at least four of the lifts, so there are at most
$\lfloor15/4\rfloor=3$ active coordinates. At each marked scalar
some active coordinate must be omitted from its lift, or the direction
would be explained on the chosen support. Each active coordinate
can be omitted at most once. This is impossible.

For any two lifts we may thus choose a third independent of them.
Their syndromes are dependent. The union of their supports must use at
least nine sites, so each support has size three and every pair is
disjoint. This also rules out six or more hits.

Let $f_i$ be the monic cubic vanishing on the $i$th support $D_i$, and
$\lambda_i$ its syndrome viewed as a functional on polynomials of degree
at most seven. For three different indices $i,j,k$, the functional
$\lambda_i$ is a linear combination of $\lambda_j$ and $\lambda_k$.
Thus $\lambda_i(f_j f_k g)=0$ for every $g$ of degree at most one.
Writing $c_{i,x}$ for its three nonzero lift coefficients, the vector
$$
                (c_{i,x} f_j(x)f_k(x))_{x\in D_i}
$$
lies in the one-dimensional kernel of the two Vandermonde rows.
Replace $k$ by a fourth index $r$. The two vectors are proportional
and all entries nonzero. Consequently $f_k-c f_r$ is a multiple of
$f_i$ for some nonzero $c$. We may use any three indices $i,k,r$
and pick $j$ outside them. Hence all five cubics lie on one pencil.

## Exact finite classification

The three elementary symmetric functions of a triple are affine
coordinates of its monic cubic, up to fixed signs. Parametrize roots by
exponents of a primitive 16th root $z$. The first triple can be moved
by translation and multiplication by an odd unit to one of nine
representatives. Translation scales the domain. Multiplication by a
unit is a **change of generator** and must allow all primitive roots
in the test. No assumption that this is a field automorphism is used.

For first triple $S$, take two other triples $T,U$ disjoint from $S$
and each other. Form the three two-by-two minors of the differences
of their affine points from the point of $S$, in
$\mathbb Z[Z]/(Z^8+1)$. A common pencil makes all three vanish at
the same primitive root in the residue field. For any of these minors
the integer norm is calculated by applying
$$
            a(Z^2)+Z b(Z^2)\longmapsto a(Y)^2-Y b(Y)^2
$$
three times, halving the negacyclic modulus degree each time.
Vanishing at one root implies vanishing of the integer norm modulo
the characteristic. The absolute gcd of the three norms, with powers
of two removed, therefore gives a necessary prime filter. An integral
zero gcd is retained in every characteristic.

There are $9\binom{13}3\binom{10}3/2=154440$ such rows.
Four have zero gcd. For any fixed first two triples there are fewer
than three possible further triples with zero gcd. Hence some nonzero
gcd must contribute the characteristic for a five-fiber pencil.
Trial division leaves 44 odd primes. For each first pair and remaining
prime, compute the gcd of $Z^8+1$ and the three minors modulo that
prime for each eligible third triple. Three further disjoint triples
can be used together exactly when their three gcds have a common
nonconstant factor. This last test is essential because separately
vanishing norms may correspond to different primitive roots.

Only the following characteristics pass. The second column specifies
the generator used to verify the examples.

| Characteristic | Generator | Five exponent triples |
|---|---|---|
| 17 | $14$ | $(0,1,3),(9,13,14),(2,6,12),(5,7,8),(10,11,15)$ |
| 31 | $z^2+17z+1=0$ | $(0,1,2),(10,13,14),(3,7,12),(4,5,8),(6,11,15)$ |

The polynomial in the second row is irreducible over the prime
field. Every field of characteristic 31 containing the grid contains
its roots, since they have order 16.

## The reverse direction and the tolerance

Let $P,Q$ be the first two monic cubics. Use a syndrome $a$ supported
on the roots of $P$ with coefficients $1/(P'(x)Q(x)^2)$ and a syndrome
$b$ on the roots of $Q$ with coefficients $1/(Q'(x)P(x)^2)$.
For every $g$ of degree at most four,
$$
         a(Qg)+b(Pg)=\sum_{PQ(x)=0}\frac{g(x)}{(PQ)'(x)}=0
$$
by Lagrange interpolation on the six sites. Hence
$(a+t(b-a))((P+t(Q-P))g)=0$ for all $t$. For each of the five
cubic fibers this is precisely membership in its syndrome span,
since the annihilator is generated by its five shifts. The direction
cannot belong there as well, since the plane contains both original
disjoint supported syndromes. Every syndrome has a row representative.
The program checks the five hits and the exclusion of the direction
in both examples. The labels are $0,1,8,15,16$ in characteristic 17
and $0,1,22+14z,28+8z,30+30z$ in characteristic 31.

To see the universal lower construction at $B$ errors, assign both
rows zero on $n-B-1$ common sites and use $(-t,1)$ at each remaining
site with distinct $t$. Each such $t$ has the zero polynomial on the
common sites plus its own site. The direction cannot be explained on
that set since the common sites already force a degree-below-$k$
polynomial to vanish. This gives $B+1$ labels and works for $B=0$
as well. In particular it gives four labels at three errors.

Neither exceptional characteristic can have budget four.
$17^{31}$ and $17^{32}$ have budgets zero and six. The budgets
at $31^{26}$ and $31^{27}$ are one and 54. All other prime powers
of these characteristics lie farther away. The new safety count
thus covers the missing 16-site case. For every other positive budget
and length in the statement, $3(B-1)+k\le n$ and $B+1+k\le n$,
so the granularity ladder applies. Scalar and positive-width MCA
coincide by [interleaving stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean).

For a concrete prime instance take $p=1113\cdot2^{120}+1$.
The Proth witness is 19, with $19^{(p-1)/2}=-1\pmod p$. Thus
$19^{(p-1)/16}$ has order 16. The budget is four and all four first
failures on this grid equal four.

Run `python3 scripts/probes/probe_sixteen_mca_cubics.py` from the
repository root to reproduce the classification and the examples.

## Extending the budget range

Put $a=\lceil(n-k)/2\rceil$. The same four-rate classification extends
to the following statement on every smooth prize domain with $n\ge16$:
for $0\le B\le9$, the first failure is
$$
                         \min(B,a)
$$
at every positive width, including $n=32,k=16,B=8$ by the
[overlapping-triangle exclusion](mca-quartic-triangles.md). The statement
combines written proofs and finite computation with earlier bounds. Its proof does not assume that the field
is prime.

For $k=1$ the [constant-code classification](sixteen-mca-constants.md)
covers the only case, $n=16$. At rates below half with $k\ge2$, the
[apolar endpoint formula](apolar-unique-range-all-rates.md#exact-endpoint-for-rates-through-one-third)
applies since $3k\le n+2$ and $2a+1\ge13$. At half rate and $n\ge64$
the granularity ladder gives the result directly, since
$3(B-1)\le24\le n-k$ and $B+1\le n-k$ for positive $B$.

At half rate and $n=16$, there are at most five bad labels at three
errors. The bound of four at budget four was proved above. At four
errors, two disjoint sets of five points give ten bad labels by the
two-head construction in the same endpoint formula. That construction
uses only $n=k+2a$ and $k\ge2$.

At half rate and $n=32$, the ladder settles $B\le6$. At six errors
the apolar bound has $S_e=5,m_e=3$ and gives at most seven labels.
The spike gives eight at seven errors. At seven errors the apolar
bound has $S_e=3,m_e=3$ and gives at most nine. At eight errors the
two-head construction gives eighteen. Thus $B=7$ and $B=9$ are
settled. At $B=8$ the [two triangles](mca-quartic-triangles.md)
exclude nine labels at seven errors on every supplied smooth grid.
That gives the same first failure of eight errors.
