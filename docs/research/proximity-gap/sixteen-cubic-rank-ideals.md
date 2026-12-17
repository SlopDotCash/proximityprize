# When characteristic affects the sixteen-site cubic count

On eight sites of a smooth sixteen-site coset the five-hit cubic list
has size at most **seven outside characteristic three**, with no height
condition. Seven occurs in every odd characteristic, and the two
order-eight cosets attain **eight in characteristic three**. For the
six-site heads, 84 possible collision characteristics suffice to capture
every change in the ratio partitions. Only four of these characteristics
increase any maximum matching price.

Consequently the [written 68-label MCA bound](sixteen-cubic-matching-prices.md)
applies in all characteristics outside 3, 7, 17 and 31, at every positive
width. Outside the 84 primes even the full pricing table at 65537 is valid.
This extends the range of the [joint matching argument](sixteen-cubic-joint-matchings.md)
for 67. It leaves the guard for the finer [seven-cubic classification](sixteen-cubic-seven-rigidity.md)
unchanged. The [verifier](../../../scripts/probes/probe_sixteen_cubic_rank_ideals.py)
checks the local finite statements. The field transfer and global assembly
are written arguments.

## 1. Replace a large minor-height guard by an ideal certificate

Normalize the domain to the sixteenth roots and put `R = Z[z]/(z^8+1)`.
For an ordered five-set T, the condition that a word be cubic on T is

```
Σ(i∈T) (-1)^position(i) Vandermonde(T\{i}) w(i) = 0.
```

On an eight-set E, subtract its cubic interpolant on four anchors. Restrict
these equations to the four remaining word coordinates. If eight distinct
cubics each have at least five hits, choose five hits from each. Their
complementary triples meet pairwise in at most one point. At most eight such
triples fit on eight points; at equality every point has degree three. The
previous complete enumeration gives 840 labeled packings, independently
reproduced as the S₈ orbit of one packing.

There are 129 orbits of eight-sets under exponent transformations `i ↦ ai+b`,
with a odd. Their complete orbit union is all 12,870 eight-sets. This reduction
is valid for a certificate at **every** primitive root: translation rescales
the variable, and changing a replaces the chosen primitive root by another
one. It does not assert that exponentiation by every odd a is a field
automorphism in finite characteristic. Reordering anchors is a change of
coordinates on the quotient by cubic words.

For each of the `129·840 = 108,360` matrices, enumerate four-row minors and
compute the gcd of the odd parts of their integer norms. Stop when that gcd
is one. Two independent determinant formulas are checked for every computed
minor. The result is

| Number of cases | Odd gcd of selected minor norms |
|---:|---:|
| 108,358 | 1 |
| 2 | 6561 = 3⁸ |

The two remaining cases both have support mask 21845, the even exponents;
their packing indices in the reproduced enumeration are 154 and 306. All
70 minors are included in each of these two gcds. Overall, 181,497 minors
are computed. Every one of the 74,770 distinct nonzero determinant polynomials
has its norm independently checked by a FLINT integer resultant, and Python
independently recomputes every reported gcd.

Here is the transfer argument. For an algebraic integer D, `Norm(D)` lies in
the ideal `(D)` of R, for example by the adjugate of multiplication by D.
If all four-row minors vanish at a primitive root in characteristic p, p
divides every one of their integer norms. It therefore divides their gcd.
The table excludes this for every odd p other than three. In characteristic
zero one nonzero minor suffices. No height estimate or Frobenius orbit bound
is needed.

Consequently **every cubic list at five hits on eight of the sixteen roots
has size at most seven in every odd characteristic except three**. In
characteristic three it still has size at most seven unless the eight-set is
one of the two order-eight cosets. The previous seven-word template attains
seven in every odd characteristic, so seven cannot be replaced by six.

## 2. The characteristic-three exception is real and sharp

On `F₉*`, take the received word `w(x)=x^5`. There are eight affine F₃-lines
that do not contain zero. For each such line L, let T be its five-point
complement in `F₉*`. Since the sum of the three points of L is zero and the
sum of all eight nonzero field elements is zero, `Σ(T)=0`. Thus

```
Q_T(X) = ∏(t∈T)(X−t) = X^5 + a₃X³+a₂X²+a₁X+a₀.
f_T(X) = X^5 − Q_T(X)
```

is cubic and agrees with w exactly on T. These eight cubics are distinct;
no cubic has six hits because its difference from `X^5` has degree five.

Both order-eight cosets occur as supports inside every smooth sixteen-site
domain in characteristic three, after rescaling the variable.

A [direct Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicCharacteristicThree.lean)
gives all eight decoder polynomials and proves list completeness using a
single factorization and a universal packing argument. See the
[local proof](sixteen-cubic-seven-rigidity.md#why-characteristic-three-needs-separate-treatment).

## 3. Exhaust the possible six-core ratio collisions

For a full six-core C and a selected full eight-support `C∪{a,b}`, every
additional local five-core is `T∪{a,b}` with `T⊂C`, `|T|=3`. Its consistency
forces the ratio

```
Z_T(a)/Z_T(b),             Z_T(X)=∏(i∈T)(X−z^i).
```

The old edge price is the largest fiber among the twenty ratios. For two
triples sharing two points, equality is impossible after cancelling their
common factors, because `(a−x)/(b−x)` is injective on the remaining sites.
For every other pair, form the cross-multiplied difference in R. Endpoint
pairs reduce, by the same translation and Galois norm symmetry, to
`(0,1),(0,2),(0,4),(0,8)`.

The verifier enumerates all cases. The 238,298 nonzero differences have
104 distinct odd norm values. Their exact factorizations contain **84 odd
primes, all at most 4513**. Every distinct difference polynomial has a second
norm computation by an integer resultant; factorizations are multiplied back
and all factors are checked prime by trial division. Outside these 84 primes
the ratio partitions are exactly the characteristic-zero partitions. The
reference prime 65537 is outside the set, so its old prices are exact there.

For each candidate prime, choose an irreducible factor of `X^8+1` by a fixed
lexicographic rule, and use its distinguished root consistently in locator pricing. Every field containing the roots
contains this finite splitting field, after choosing the generator of its
sixteen-root group appropriately. Enumerate all 280 dihedral six-core
representatives, all 45 exterior pairs and all twenty triples per pair.
The maximal price sums for s disjoint exterior pairs are

| Characteristic | s=1 | s=2 | s=3 | s=4 | s=5 |
|---|---:|---:|---:|---:|---:|
| all other odd characteristics | 4 | 7 | 10 | 13 | 15 |
| 3, 31 | 4 | 7 | 10 | 13 | 16 |
| 7 | 4 | 8 | 11 | 14 | 17 |
| 17 | 4 | 8 | 12 | 16 | 20 |

Every partial matching extends to one of the 945 perfect matchings of the ten
exterior sites. Taking the s largest weights in each perfect matching therefore
exhausts the partial matching problem. This is exact integer arithmetic.

Together with the local seven-list exclusion, the original 68 proof now works
in every odd characteristic except `3,7,17,31`. Its all-length invoices,
incidence mass bound, conditioners and rich-head cases are replayed unchanged.

## 4. A prime-power gap at the sponsor budget

For every prime $p$ in the 84-element list there is an explicit integer
$k$ such that

$$
p^k < 62·2^{128} < 71·2^{128} ≤ p^{k+1}.
$$

Consequently no finite field of those characteristics has budget
$B=⌊q/2^{128}⌋$ between 62 and 70 inclusive. The first surviving power
above the left endpoint is already above the entire interval. This is a
statement about prime powers, independent of the choice of coset.

The [Lean table](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicCollisionWindow.lean)
checks all 84 gaps and proves a reusable implication. Suppose a count is
at most 71 unconditionally and at most $n≥62$ outside these characteristics.
It is then within budget on any supplied field with $B≥n$. For example,
$q=2309^{12}$ is 1 modulo 16 and has budget 67. Even the exponent eight
does not make $2309^8$ exceed $2^{160}$. Thus the original height test
alone does not certify that example. The table does not assert that the
conditional count is as small as 62.

## Checks and scope

The [minor lemma](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicRestrictionRank.lean)
uses a Bézout combination of norm multiples to deduce nonvanishing.
It also shows that changing the basis of two residual modes preserves
their common zeros and projective classes. The parent rank and matching
enumerations run outside Lean. The small-characteristic computations
use FLINT field arithmetic with an independent coefficient-convolution
check. On the integral side each four-site Vandermonde cofactor has
coefficient 1-norm at most 64. The largest intermediate 1-norm in the two
determinant formulas is at most $24·64^4<2^{29}$. The norm tower itself
uses unbounded integers.

Use Python 3 with python-flint, SymPy and NumPy, plus a C++17 compiler
and GMP development headers and libraries. On macOS, make the GMP include
and library directories visible to the compiler.

```sh
python3 -B scripts/probes/probe_sixteen_cubic_rank_ideals.py
python3 -B scripts/probes/probe_sixteen_cubic_joint_matchings.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicRestrictionRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicCollisionWindow.lean
```

Neither the production-length bounds nor the exact value of the global
sixteen-site count follow from these local results.
