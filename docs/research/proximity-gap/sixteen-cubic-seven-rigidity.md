# Seven-cubic rigidity and the exceptional-support bound

On eight sites chosen from a smooth sixteen-site coset, the seven-word
boundary is completely classified. Modulo adding a cubic and multiplying
by a nonzero scalar, there are **48 exceptional received-word classes on
34 supports**. Each has exactly seven cubic words with at least five hits;
each of those words has exactly five hits. Every received word on each
of the other **12,836** eight-subsets has at most **six** such cubics.

In a family of distinct projective MCA-bad labels, with one full decoder
support selected per label, at most **three** selected eight-supports can
have seven full five-core heads. This bound is attained by an explicit
received pair. Consequently, if none of the selected full supports
contains a joint cubic head with six or more hits, the family has at most
**58 labels**, including supports longer than eight and all positive
interleaving widths.

These statements hold in characteristic zero or under the unchanged guard

```
p^b > 2^160,     b = |⟨p,−1⟩ in (Z/16Z)×|.
```

In particular, p > 2^80 suffices. The field need not be prime. The two
individual local templates exist in **every odd characteristic**; the
classification and coexistence bounds require the guard. The statements
are computer-assisted written theorems with exact certificates. They do
not improve the unrestricted [global bound 67](sixteen-cubic-joint-matchings.md),
determine M₈, or change a named-prime or BLS-to-256-bit production cutoff.

The [verifier](../../../scripts/probes/probe_sixteen_cubic_seven_rigidity.py)
contains the complete finite certificates. The
[explicit-template Lean module](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicSevenRigidity.lean)
proves seven distinct cubic evaluation words and their exact full supports.
The [linear-code Lean module](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicExceptionalCoexistence.lean)
proves the one-mode obstruction, kernel identity and final invoice arithmetic.
Neither module asserts that Lean has checked the finite classification or
the global geometric assembly.

## 1. Two local templates

Write z for a primitive sixteenth root and identify sites with their
exponents. The first template is the sharp local example from the
[joint matching proof](sixteen-cubic-joint-matchings.md#4-a-sharp-local-obstruction-to-the-next-improvement):

```
E₁ = {0,1,2,3,4,9,10,11},
u = 0 at 0,1,2,3,4,
u₉ = −z⁵,       u₁₀ = z−z⁴,       u₁₁ = 1.
```

The second is on an order-eight coset:

```
E₂ = {0,2,4,6,8,10,12,14},
u₀ = −z²,       u₂ = −z⁴−z⁶,       u₄ = 1,
u = 0 at 6,8,10,12,14.
```

Its seven full five-hit sets are

```
{0,2,6,12,14}, {0,2,8,10,14}, {0,4,6,10,14},
{0,4,8,10,12}, {2,4,6,8,14}, {2,4,6,10,12},
{6,8,10,12,14}.
```

The verifier interpolates on all 70 four-subsets of each template in
Z[z]/(z⁸+1). Multiplying the interpolants by eight clears denominators.
Every nonzero residual has norm a power of two, at most 2³², verified
independently by integer resultants. Thus the full-support profiles persist
in every odd characteristic, including roots outside the prime subfield.

For the second template put y=z². The Lean module uses the center 8u and
seven explicit coefficient vectors of length four. For every field,
y⁴+1=0 and 2≠0 imply that each evaluation word has exactly its stated five
hits and that the seven words are distinct. Every nonzero residual is
certified by an explicit polynomial inverse up to a power of two. These
are identities and nonvanishing proofs in the Lean kernel, not calls to
an external evaluator. In odd characteristic y⁴=−1 also ensures that the
eight powers of y are distinct.

## 2. Complete inverse classification

Suppose seven distinct cubics each agree with a word on at least five
of the eight sites E. Choose five hits from each. Distinct cubics meet
in at most three sites, so their complementary triples intersect in at
most one point. There are exactly **22,080** labeled seven-triple packings
on eight points. A complete recursion and an independent permutation-orbit
construction agree; the four S₈ orbit sizes are

```
240, 5040, 6720, 10080.
```

Subtract the unique cubic interpolant on the first four sites of E.
The remaining word has four coordinates. Each chosen five-set supplies
one homogeneous equation with signed four-site Vandermonde cofactors.
The resulting seven-by-four matrix has rank four unless the configuration
is exceptional.

Rotation and reflection reduce the 12,870 eight-subsets to 440 representatives.
Rotation preserves cubic interpolation by rescaling the variable. Reflection
preserves it by the transformation f(X) ↦ X³f(X⁻¹), with the corresponding
nonzero site multipliers on received values. The exhaustive calculation
makes **9,715,200** rank tests at the reference primitive root in F₆₅₅₃₇.
Every rank-four test also checks the determinant of four selected original
rows by an independent two-by-two Laplace expansion. Exactly ten matrices
have rank three:

| Eight-set mask | Number of rank-three packings |
|---|---:|
| 3615 | 1 |
| 9645 | 1 |
| 21845 | 8 |

The masks use bit i for exponent i. Mask 3615 is E₁ and 21845 is E₂.
Mask 9645 belongs to the first template's Galois orbit.

For each of the ten survivors, the verifier computes a nonzero kernel
vector from three-by-three cofactors in Z[z]/(z⁸+1), and checks all seven
equations exactly. The nonzero cofactor norms are powers of two with
exponents in {33,34,37,38,58,60,64}. Thus these matrices have rank exactly
three in every odd characteristic. Their noncubic solutions form precisely
one one-dimensional subspace modulo the cubic evaluation space.

The complete template orbits, allowing z to be replaced by any primitive
root zᵃ and allowing rotations, contain 32 and 16 classes respectively.
This is an integral Galois operation on the formulas, not an assertion
that every odd power is an automorphism of a fixed finite field. Direct
comparison with all ten survivor orbits proves completeness. The first
orbit gives one word class on each of 32 supports. The second gives eight
classes on each of the two order-eight cosets. Hence there are 48 word
classes on 34 supports. Distinct classes have distinct full five-support
families, so this counts actual word lines, not duplicate descriptions.

### Why the reference calculation transfers

A four-site Vandermonde cofactor has absolute value at most 16 at every
complex embedding: apply Hadamard to its four rows (1,x,x²,x³), each of
norm two. Restricting a consistency row to four columns gives norm at
most 32. A four-by-four minor therefore has absolute norm at most 2¹⁶⁰.
A nonzero reduction at the reference root proves that the integral minor
is nonzero in characteristic zero.

Inversion multiplies each full consistency row and each column by
root-of-unity units. A vanishing minor at z therefore also vanishes at
z⁻¹. Frobenius propagates vanishing along its orbit, so at least b distinct
roots of X⁸+1 modulo p are zeros. The determinant of multiplication by
the minor has nullity at least b modulo p; Smith normal form gives
pᵇ dividing its norm. This contradicts the stated guard. This is exactly
the [earlier four-minor transfer](sixteen-cubic-matching-prices.md#eight-five-cores-cannot-fit-in-an-eight-support),
now applied to the complete seven-packing census.

Every surviving word has exactly seven five-hit cubics and no six-hit
cubic, by the integral template checks. Choosing seven from a hypothetical
larger list would force one of those same words, so the classification
also excludes lists larger than seven without a separate eight-packing
argument. Affine scaling transports the result from μ₁₆ to every coset.

## 3. Four exceptional supports cannot coexist

Use full supports and full joint heads throughout. A selected support is
nonjoint. On an exceptional eight-support E, a projective row change and
subtraction of two cubics identify the local pair with (w,0), where w is
one of the classified scalar words. Thus E has exactly its seven full
five-core heads. Any such head cannot extend outside E, since its scalar
combination already equals the selected decoder on four sites and hence
identically; every joint hit would be another hit of that decoder.

For two selected labels, their different projective directions recover a
joint cubic head on the intersection of their supports. Four-anchor
uniqueness gives the following necessary compatibility test between the
48 exceptional configurations:

* An intersection of at most three sites is allowed.
* An intersection of four sites must lie in none of the seven five-cores
  of either configuration. Otherwise full-head closure enlarges the
  intersection to at least five sites.
* An intersection of five sites must be one of the seven cores of both.
* An intersection of at least six sites is impossible.

The exact graph has 48 vertices, degree 16 at every vertex and 384 edges.
It has exactly **128 four-cliques** and no five-clique. A recursive
intersection search and a direct test of all four-subsets agree.

Pairwise compatibility is insufficient. For each four-clique, impose all
28 five-core consistency equations on a scalar word on the full sixteen
sites. Subtract its interpolant on sites 0,1,2,3. The remaining twelve
coordinates satisfy a matrix of rank at least **eleven**. For each clique,
the verifier selects an eleven-by-eleven minor and computes its norm as
the determinant of the corresponding 88-by-88 integer multiplication
matrix. FLINT determinants and an independent, reversed-row Bareiss
implementation agree on all 128 norms, with every exact division checked.

The norms have 127 through 197 bits. We do **not** claim that their sizes
fit the 2¹⁶⁰ guard. Instead their complete odd prime divisors are

```
3,7,17,31,47,79,97,113,127,191,193,223,257,577,607,641,929,
1151,1231,1249,2719,2879,5903.
```

Each factorization is multiplied back and each prime is checked by exact
trial division. Since 5903⁸<2¹⁶⁰ and b≤8, the existing guard excludes every
one of these characteristics. The eleven-rank statement therefore holds
under the original guard, with no increased field requirement.

There is at most one global noncubic mode left. Write the two received
rows as a·w+f and b·w+g, with f,g global cubics. On any nonjoint support,
a decodable combination (α,β) must satisfy αa+βb=0: otherwise decoding that
combination also decodes w there, and therefore decodes both received rows
jointly. Two such directions have zero determinant. The Lean theorem
`two_supports_same_direction` proves this statement for arbitrary linear
codes on two possibly different supports. Four selected distinct labels
are therefore impossible. At most three exceptional supports coexist.

### The bound three is attained

The verifier constructs a received pair from the common scalar kernel of
three configurations on supports with masks

```
3615, 14460, 50055.
```

Its normalized scalar space has dimension three. A rational block solve
produces three integral word vectors after clearing the sole denominator
two; every original consistency equation is then checked independently.
Use coefficient vectors (1,2,3) and (3,5,7) for the received pair. Exact
interpolation gives three distinct projective bad directions with these
**full** eight-supports, and seven full five-core heads at each support.

Thirty nonvanishing expressions certify the directions, all exterior
nonhits and pairwise direction separation. Their norms, at most 86 bits,
are independently verified by resultants. The largest prime divisor is
247649, and 247649⁸<2¹⁶⁰. The same field guard excludes every divisor.
Thus three is the exact maximum, in the stated range, for the number of
these exceptional selected supports. This is not a 30-label construction
or an example attaining the following 58 bound.

## 4. The sector with no six-core has at most 58 labels

More precisely, let M be any selected family of distinct bad projective
labels such that **each selected full support contains no full joint head
of size six or larger**. Other labels or heads outside this selected family
are irrelevant. The hypothesis is about the full support, not just a
chosen eight-site mark. This includes the case where every global joint
head has at most five hits.

Use the positive Gram kernel already established in the
[overlap proof](sixteen-cubic-overlap.md):

```
F(t) = 3(t−1)(t−2)(t−4)/16
     = 1+(177/26)g₁(t)+14g₂(t)+(126/13)g₃(t).
```

It satisfies F(8)=63/2, F(5)=9/4 and F(t)≤0 for integer 0≤t≤4.
Represent every full support by the average of all its eight-marks, so
M² is at most the total Gram energy.

An ordinary full eight-support has at most six full five-core heads by
the classification. Each has at most two other selected sections, because
the fresh sets have at least three sites and are disjoint outside its
five-core. Its row invoice is at most

```
F(8)+12F(5) = 117/2.
```

An exceptional full eight-support has row invoice at most
F(8)+14F(5)=63, and there are at most three of these.

For a longer full support, a marked five-intersection is a full five-core;
a larger full core is excluded by the hypothesis. The complementary
triple packing on an eight-mark has at most eight members. Each core
still has at most two other sections. Thus every longer off-diagonal
invoice is at most 16F(5). Its averaged diagonal is at most 37/2, by the
exact intersection formula from the
[saturated-overlap proof](sixteen-cubic-saturated-overlap.md). The total is
at most 109/2, below 117/2. The verifier independently checks all lengths
9 through 16 both by hypergeometric sums and by literal eight-subset
averages. No long decoder is dropped or replaced by a short full support.

Consequently

```
M² ≤ energy ≤ (117/2)M + 3·(9/2) = (117M+27)/2.
```

At M=59 the gap is **16**, and increases thereafter. Hence M≤58. The
previous seven-core bound, combined with this same older Gram kernel and
the longer-row estimate, already implies 63 in this field range. The classification and coexistence theorem lower that bound to 58.
The transfer to the stated characteristic range uses integer norms. Generic scalarization as in the
[all-direction argument](sixteen-cubic-all-directions.md) extends the
statement to every positive interleaving width while preserving the full
supports, full heads, bad labels and characteristic guard.

The restriction on six-cores is not discharged for arbitrary received
pairs. Families containing six-core or richer sections still require the
existing global case analysis. The global result remains 29≤M₈≤67 in
the previously stated field range; no new exact sponsor budget interval
is asserted here.

## Why characteristic three needs separate treatment

[Lean proves an exact local maximum of eight](../../../ArkLib/Research/ProximityGap/Frontier/SixteenCubicCharacteristicThree.lean)
on the eight distinct eighth roots of unity in characteristic three.
The word is $w(x)=x^5$. The complete list at five or more agreements is
indexed by the eight sites $a$ and consists of the cubics

$$
D_a(X)=a^2X^3-a^3X^2-a^4X-a^5.
$$

In characteristic three a single factorization works for all eight choices,

$$
(X^3+a^2X-a^3)(X^5-D_a(X))=X^8-a^8.
$$

Every site is a root of at least one factor. The first has at most three
roots and the second at most five. Thus each decoder hits exactly five
sites. The coefficients of degrees three and two recover $a^2$ and $a^3$,
so the eight nonzero parameters give different polynomials.

To see that the list is complete, the theorem `eight_upper` works on
**any eight distinct points over any field**. Mark five hits per decoder.
Two distinct cubics share at most three marked hits, so their complementary
triples meet in at most one point. At each site the triples through it
use disjoint pairs of the other seven points. There are at most three
such triples per site, hence at most $8·3/3=8$ decoders. Lean combines
the two directions in `exact_list`. This proves a local list obstruction.
The global count of projective bad labels is a different question.

## 5. Replay and proof boundary

Run from the checkout root:

```sh
python3 -B scripts/probes/probe_sixteen_cubic_seven_rigidity.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicSevenRigidity.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenCubicExceptionalCoexistence.lean
```

The Python verifier needs g++ and the installed SymPy/FLINT libraries. Its
compiled program and all intermediate files live in a temporary directory
under /tmp. It uses exact integers and rationals, no optimizer, no floating
point and no external scratch certificate. All data needed for reproduction are in the verifier.

The fourteen Lean axiom audits allow only propext, Classical.choice and
Quot.sound. Lean proves the explicit second template's exact supports and
word distinctness, the general one-mode obstruction, the positive-kernel
identity and the rational 58 cutoff. The finite packing/rank census,
characteristic transfer, quartet norm certificates, sharp-three received
pair, Gram realization, scalarization and MCA assembly remain written
and exact-replay mathematics. No admission, new axiom or native_decide is
introduced.
