# Cyclic locator spans through degree five

For each of the two named primes, coefficient vanishing transfers from the
complex dyadic grid to the prime field **for every split locator of degree at
most four on 32,768 roots, and of degree at most five on 2,048 roots**. Consequently
all dimensions, inclusions and equalities between **cyclically closed** spans of
these locators transfer. Their homogenized orbit ideals have identical monomial
Gröbner bases and Hilbert functions in every degree.

A more specific conclusion does not require including an entire orbit: **three
pairwise disjoint multiplicative translates of a five-element support cannot
have dependent locators** on the named 2,048-root grids. For a four-element
support on the named 32,768-root grids, three disjoint translates have dependent
locators exactly when the support is a coset of the fourth roots. These
statements also hold in characteristic zero at every dyadic order.

These are bounded-degree, cyclic-family results. They do not transfer arbitrary
locator spans, classify arbitrary three disjoint fibers in the named fields, or
determine a prize threshold.

[Exact verifier](../../../scripts/probes/probe_pp26_lift.py) ·
[Lean algebra](../../../ArkLib/Research/ProximityGap/Frontier/PrizeLift.lean)

## Quantifiers and the prior boundary

Write

```
p1 = 365375409332725729550921208179070755120141565953
p2 = 730750818665451459101842416358141509841924915201.
```

For either prime, choose **any** primitive root of the relevant dyadic order.
The statements hold over every extension of that prime field, on every
multiplicative coset of the subgroup, for every allowed support and every
family of such supports. Changing the primitive root permutes the tested
exponent labels; scaling the grid multiplies each coefficient by a nonzero
scalar. All smaller dyadic orders at least eight are covered by subgroup inclusion.

The existing [order-128 transfer](mu128-unit-ellipsoid-transfer.md) handles all
locator-ratio comparisons, without a degree-four/five or cyclic-closure
restriction. The [joint order-256 theorem](mu256-joint-transfer.md) needs the
same layout to satisfy comparisons at both named primes. Single-prime
order-256 comparisons have counterexamples. The result here increases the
order substantially **within a narrower class**; it is not an improvement of
every hypothesis or conclusion of either prior theorem.

At production length `n = 2^30`, the two budgets at tolerance `2^-128` are
`B1 = n` and `B2 = 2n`. No budget hypothesis is needed for the span theorem.
Its power-substitution consequence below applies to polynomial heads below
every prize dimension `k = n/2, n/4, n/8, n/16`, but does not bound the number
of bad scalars or list members at any error count.

## The coefficient classification in characteristic zero

Let `N >= 8` be a power of two, let `zeta` be a primitive complex `N`th root,
and put

\[
 F_A(X,Y)=\prod_{a\in A}(X-\zeta^aY)
       =\sum_{j=0}^d(-1)^j e_j(A)X^{d-j}Y^j,
 \qquad d=|A|.
\]

A sum of dyadic roots is zero exactly when its multiset of exponents can be
paired antipodally. Indeed `Phi_N(T)=T^(N/2)+1`, and reducing a sum modulo this
polynomial gives coefficient `c_r-c_(r+N/2)` at each `0 <= r < N/2`.
In particular an odd number of such roots cannot sum to zero.
Moreover `e_(d-j)(A) = e_d(A) e_j(A^-1)`. Thus the coefficients through the
middle determine the complete vanishing pattern, uniformly over all supports.

The resulting possibilities are:

| Degree | Root pattern | Nonzero coefficient indices `j` |
|---:|---|---|
| 1 | any | `0,1` |
| 2 | antipodal pair | `0,2` |
| 2 | otherwise | `0,1,2` |
| 3 | any | `0,1,2,3` |
| 4 | fourth-root coset | `0,4` |
| 4 | two antipodal pairs, not a fourth-root coset | `0,2,4` |
| 4 | `{a,-a,b,a^2/b}`, not a fourth-root coset | `0,1,3,4` |
| 4 | otherwise | `0,1,2,3,4` |
| 5 | a fourth-root coset and one further root | `0,1,4,5` |
| 5 | otherwise | `0,1,2,3,4,5` |

Here root patterns use actual roots, rather than exponent labels.

For quartics, `e1=0` is exactly two antipodal pairs. If `e2=0`, pair the six
edge products of four roots antipodally. A pairing of two incident edges
already gives antipodal roots. If every paired pair of edges is disjoint,
the three equations are `ab=-cd`, `ac=-bd`, `ad=-bc`; the first two give
`b^2=c^2`, again forcing an antipodal pair by distinctness. Write the roots
as `a,-a,b,c`. Then `e2=-a^2+bc`, proving the displayed classification.

For quintics, suppose `e2=0` and pair the ten edge products antipodally.
If two paired edges meet, the roots contain an antipodal pair. Otherwise
we have a partition of the edges of `K5` into five disjoint-edge pairs.
Each vertex is omitted from exactly one pair: it occurs four times among
the ten edges, and at most once in each pair. Up to relabeling there is
only one partition. To see this, fix `(01,23)`. The pair containing `02`
cannot be `(02,13)`, which also omits vertex 4. Its other two possibilities
are equivalent under the stabilizer of the first pair; choose `(02,14)`.
The remaining pairs are forced to be `(03,24)`, `(04,13)`, `(12,34)`.

With roots `a,b,c,d,e`, these five pairs assert

\[
 ab=-cd,\quad ac=-be,\quad ad=-ce,\quad ae=-bd,\quad bc=-de.
\]

Multiplying the first two and cancelling `bc` gives `a^2=de`.
Multiplying the last three and cancelling `bcde` gives `a^2=-de`, a
contradiction. This algebraic step is kernel-checked in
`disjoint_edge_pairing_impossible`.

There is therefore an antipodal pair, say `a,-a`. The remaining roots
`b,c,d` satisfy `bc+bd+cd=a^2`. Pair the four roots of unity
`bc,bd,cd,-a^2` antipodally. The term `-a^2` must pair with one of the other
three; the remaining two share a factor, forcing another antipodal pair.
Write the five roots as `a,-a,b,-b,c`. Now `e2=-(a^2+b^2)`, so `b^2=-a^2`.
The first four roots are exactly a fourth-root coset. Conversely its locator
times `X-c` has precisely the four coefficient indices `0,1,4,5`.

The verifier independently checks the quintic argument by all 945 matchings
of the ten labeled edges. For each it computes integer matrices `U,V` with
`U A V` diagonal, checks the identity and both determinants `+1` or `-1`,
and solves the congruences symbolically for **every** dyadic `N >= 4`.
The only nonzero diagonal entries are 1, 2 and 5. Constants are represented
as multiples of `N/4`, with free parameters retained as integer slopes.
There are 270 consistent patterns and 60 nonduplicate parameter charts;
every such chart explicitly contains a fourth-root coset. This is an
independent exact finite certificate for an all-order statement, not a
sample of orders and not a Lean proof of the whole classification.

## Fitting ideals and Gröbner bases

For a fixed support of size `d<N`, work over
`R = Z[zeta, 1/N]`, and use the coefficient basis indexed by `j=0,...,d`.
The column for the translate `zeta^t A` is

\[
 M_{j,t}=(-1)^j e_j(A)\zeta^{jt},\qquad 0\le t<N.
\]

Right multiplication by the inverse Fourier matrix takes `M` to the
rectangular diagonal matrix with entries `(-1)^j e_j(A)` and remaining
columns zero. Both Fourier matrices exist over `R`: their inverse identity
is the finite geometric-sum identity and division by the unit `N`.
Consequently, for `1 <= r <= d+1`,

\[
 \operatorname{Fitt}_{d+1-r}(\operatorname{coker} M)
   =\left(\prod_{j\in J}e_j(A): |J|=r\right).
\]

This equality is over the cyclotomic integer ring with 2 inverted, not just
at the generic point. At any residue field of odd characteristic the orbit
span is the coordinate span of the nonzero coefficients. For an arbitrary
collection of supports, including mixed degrees, its cyclically closed
span has the union of those monomial positions (`X^(d-j)`, or the
homogeneous position `X^(d-j)Y^j` in the corresponding graded piece). Thus preserving each
vanishing pattern preserves every dimension, inclusion and equality of
these cyclically closed spans.

Over each field, the homogeneous ideal generated by all orbit locators is the
monomial ideal

\[
 (X^{d-j}Y^j:e_j(A)\ne0).
\]

For any collection take the union of these generators and remove divisible
ones. The resulting monomials are the reduced Gröbner basis for every monomial
order. The same description controls all homogeneous polynomial multiples
and every graded Hilbert function. For example the two quintic ideals have
quotient Hilbert functions `(1,2,3,4,5)` and `(1,2,3,4,5,2,1)`, with zeros
thereafter, and lengths 15 and 18 respectively.

This also explains the limitation of the supplied specialization lead.
[Specialization of Gröbner Bases and a Criterion for Moreno-Socías'
Conjecture, Theorem 3.1](https://arxiv.org/html/2611.39419#S3.Thmtheorem1)
explicitly assumes equality of generic and special Hilbert functions through
the chosen degree, as well as a weakly reverse lexicographic initial ideal
in the special fiber. That hypothesis cannot certify the missing rank
equality of arbitrary locator matrices. Here the Fourier computation gives
the relevant Fitting ideals explicitly, and the separate exhaustive tests
establish nonvanishing of their required diagonal entries. No conjecture
from that paper is used, nor is weak reverse lexicographicity assumed for
our monomial ideals.

## An exhaustive search with only quadratic or cubic many prefixes

Normalize one root to 1. For a degree-`d` support, choose the first `d-1`
roots, including 1, with elementary coefficients `E_j`. A final root `x`
obeys

\[
 e_1=E_1+x,\qquad e_2=E_2+xE_1.
\]

For each sorted prefix the `e1` candidate is `x=-E1`; the `e2` candidate is
`x=-E2/E1` when `E1 != 0`. Exact subgroup membership is a lookup of the
entire residue, followed by the requirement that the final exponent exceed
all prefix exponents. Hence every normalized support is considered exactly
once when it can have a vanishing coefficient. A single nonzero value need
not be visited individually. The search also checks every vanishing
three-root sum in the quartic run, covering degree three.

The branch `E1=0` is retained. If `E2 != 0` it has no `e2` solution. If
`E2=0`, every remaining distinct root is tested. For quintics this includes
the fourth-root prefix and cannot be discarded. Inverses on the nonzero
branch are computed by exact batch inversion; the product is checked to
be a unit. Every surviving zero is independently compared with its sparse
remainder modulo `T^(N/2)+1`.

At **each** named prime the completed runs give:

| Degree | Order | Prefixes | Normalized `e1=0` supports | Normalized `e2=0` supports | `E1=0` prefixes | Both prefix coefficients zero | Nonlifting zeros |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 32,768 | 536,821,761 | 16,383 | 32,765 | 0 | 0 | 0 |
| 5 | 2,048 | 1,427,465,215 | 0 | 2,555 | 1,023 | 1 | 0 |

These four runs examine **3,928,573,952 prefixes** in total. They cover
48,029,600,424,386,560 quartic supports at order 32,768 and
298,776,463,304,704 quintic supports at order 2,048 in each field;
normalization and solving for the last root avoid visiting these supports
one by one. The lower-order controls at 16,384 and 1,024 also passed
separately at both primes.

The count of normalized quartic zero sets is `N/2-1` for `e1` and `N-3`
for `e2`. The quintic `e2` count is `5(N-4)/4`: choose one of `N/4`
fourth-root cosets and one of `N-4` further roots, then use transitivity
and double counting to count sets containing 1. These formulas are
regression checks in addition to individual sparse-remainder verification.

The converse direction needs no enumeration: a zero cyclotomic remainder
is zero under every primitive-root specialization. Inversion of all roots
then covers `e_(d-j)`. The verifier includes complete predecessor-factor
Lucas primality proofs, trial-division proofs for their small prime factors,
and the exact half-order test for each primitive root. No probable-prime
or floating-point computation is part of the certificate.

## Exceptional primes really occur

Let `Theta_(N,d)` be the product of the nonzero absolute cyclotomic norms
of the coefficients under consideration over all normalized `d`-subsets.
Powers of two may be removed. For an odd prime `p`, uniform coefficient
transfer over a field containing the `N`th roots fails exactly when
`p` divides this product. A prime factor gives a maximal ideal over `p`
where that coefficient vanishes; an odd relabeling transports its primitive
root to any other choice. Conversely a coefficient that vanishes after
reduction has norm divisible by `p`. Identically zero coefficients are
excluded from the product.

For `N=16` the verifier computes the **complete** odd exceptional-prime
sets for each exact degree, including all middle coefficients and hence,
by inversion, all coefficients:

| Degree | Odd exceptional primes | Maximum absolute coefficient norm |
|---:|---|---:|
| 2 | none | 16 |
| 3 | 3, 7, 17 | 81 |
| 4 | 7, 17, 97 | 1,156 |
| 5 | 3, 7, 17, 23, 97, 113, 193, 241, 401, 433, 673 | 2,692 |

For primes not congruent to 1 modulo 16, this statement uses the extension
field containing the sixteenth roots. Each norm is checked twice, by
successive quadratic norms and by an independent multiplication-matrix
determinant. Trial division completely factors the norms. The direct
all-support controls at primes 17, 97 and 193 deliberately include
nonlifting coefficients. In particular 193 is good for quartic coefficients
on this grid and bad for quintic coefficients. Passing the lower degree
therefore cannot replace the next-degree check.

The large-order theorem excludes these failures **at the two specified
primes** by exhaustive computation. It makes no assertion that all other
large primes are good, and no inference from small-prime behavior.

## Three translates and production substitution

For three distinct translation factors `a,b,c`, coefficients with indices
`0,1,2` give a nonsingular Vandermonde minor. With indices `0,1,m,m+1`, put
`u=a^m`, `v=b^m`, `w=c^m`. The two three-row minors are

\[
 D_0=(b-a)(w-u)-(c-a)(v-u),
\]
\[
 D_1=(b-a)(cw-au)-(c-a)(bv-au).
\]

Their identity

\[
 D_1-cD_0=(c-a)(c-b)(v-u)
\]

shows that both vanish exactly when `u=v=w`. In that case all four
columns span the same two-dimensional space as the columns `1,t`, so
this tests the full rank, not only a necessary condition. Lean checks
this identity and both directions in `ruled_minors_iff` and
`power_minors_iff`, together with the Vandermonde nonvanishing.

A generic quintic has indices `0,1,2`. A special quintic has indices
`0,1,4,5`, so three distinct translates have rank two exactly when their
fourth powers agree. Their supports then share the same four-element
coset. This proves the disjoint-quintic-pencil exclusion. For quartics,
the index set `0,1,3,4` would require equal cubes, impossible for distinct
members of a dyadic group. The set `0,2,4` gives a Vandermonde matrix in
the squares, and equal squares give identical translated supports.
Only the fourth-root-coset case `0,4` permits three disjoint dependent
translates. Degree-three translates always have a Vandermonde minor.

Finally let `n=Nh`, with `N` one of the certified orders, and replace
`F_A(X,Y)` by `F_A(X^h,Y^h)`. Its roots on `mu_n` are precisely the full
fibers over `A`. The substitution is an injective linear map over each
field, and multiplying roots by `t in mu_n` induces the translation by
`t^h in mu_N`. It therefore preserves every stated cyclic-span relation
and every three-translate dependence test. At `n=2^30`, the certified
quartic degree is `4*2^15=131072`; the quintic degree is
`5*2^19=2621440`. Both lie below all four prize dimensions. Three disjoint
translates of a degree-five full-fiber support of this specified form
cannot be three full fibers of a pencil at either named prime.

This is a complete finite-to-production implication **for the stated
full-fiber cyclic class**. No theorem says that arbitrary production
heads have that form. Arbitrary non-cyclic split-locator spans and
unrestricted production pencil exclusions remain open.

## Reproduction and proof status

From the repository root, using Python 3, a C++17 compiler and GMP headers:

```sh
python3 -B scripts/probes/probe_pp26_lift.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeLift.lean
```

The probe compiles its embedded kernel in `/tmp`. `--controls-only` runs
the independent small all-support oracle, all-order symbolic certificate
and complete degree-at-most-five exceptional-prime census at order 16.
It also checks actual cyclic ranks by independent Gaussian elimination,
3,488 disjoint-translate examples, the two Hilbert functions and production
arithmetic.
`--order N --degree 4|5 --field 1|2` replays one large case, with those
controls still enabled. No downloaded certificate or Python package is
required.

* **Kernel-checked:** the ruled-surface minor equivalence, power specialization,
  Vandermonde minor nonvanishing, five-edge-pairing contradiction and the
  second coefficient after finding two antipodal pairs. All five
  `#print axioms` reports use only `propext`, `Classical.choice`, `Quot.sound`
  (the last uses only `propext`, `Quot.sound`).
* **Written mathematical arguments:** antipodal cancellation, the complete
  coefficient classification, Fourier/Fitting diagonalization, orbit ideals,
  three-translate classification and injective production substitution.
* **Exact computational certificates:** all labeled supports at the stated
  large orders and named primes; the independent 945-chart all-order check;
  the complete small-order exceptional-prime sets. These are reproducible,
  but are not kernel-checked finite-field enumeration.
* **Remaining gap:** transfer of arbitrary split-locator spans at large order
  and extraction of a certified cyclic/full-fiber class from arbitrary
  production witnesses. No prize integer changes here.
