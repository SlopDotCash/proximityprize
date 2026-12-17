# Which source polynomials can avoid the characteristic obstruction?

Use the [exact-hit construction](mca-exact-supports.md) at the BLS
scalar prime p. Keep its n = 2^30, m = 2^22, k = 128m,
B = floor(p/2^128) and t = 553650579. The following is a written result
at **520,091,245 errors**. It uses the original two-pole palette count
and short-vector separation from [the pole derivative proof](mca-pole-derivative.md).
It does not change the numerical threshold.

**Theorem.** The pair and B+1 distinct finite labels can be chosen so
that the following holds. On *every* label allow arbitrary replacement
of the source polynomial by a polynomial of degree below k of the form

    H(X) f(X^m).

Allow an arbitrary choice of at least t of its hits. For every
simultaneous fit on the resulting sets in any other characteristic
admitting a primitive n-th root, **both target rows are global
codewords**. The target polynomials are unrestricted apart from degree.
The labels in the target may be arbitrary distinct projective points.
Use the same indexing by powers, common dilation and positive widths
as in the exact-hit construction.

In fact, only 8657 source labels need this restriction for the global
conclusion. Restricting just 1116 of them bounds the total number of bad
target labels by 8388609 even with entirely new target approximants and
supports. For these 1116 labels, an unrestricted competing source
polynomial with t hits must miss at least **196608 sites in every
selection of 127 ordinary fibres together with Z**, and at least
**195220 sites in every selection of 128 ordinary fibres**.

This leaves open replacements with more dispersed hits. The conclusion
uses a choice of translations and positions within the construction.
It need not apply to arbitrary previously fixed translations.

## Why the size of the pattern space matters

Choosing a new approximant can remove the equations that encoded
addition in the lift. A count of 131-subsets of the 253 ordinary
fibres is too large to exclude unwanted hits for all B+1 source
labels simultaneously. The three required locator values cut this
count dramatically. Two small integer lattices force the same
occupancy constraints on *any* matching locator as in the construction.
Even counting every phase together now leaves enough field elements
to exclude every interaction between distinct groups. Within a group
several choices can still be possible. For most groups it suffices to
force the pole sites, while a small number of specified labels also
need their ordinary fibres forced.

## 1. Reduction to masks

Write Y = X^m, z = 7^((p−1)/256), y = z^32 and D(Y) = Y(Y²−1).
The ordinary fibres exclude y and the poles ±1. The m−1 simple
zeros Z of H include 1388 at the filler pole e and m−1389 at y.
For any polynomial Q of degree below k the difference

    H(X) R(Y) − D(Y) Q(X)

is monic of degree 132m−1. It vanishes at every agreement on ordinary
sites or on Z. Thus at least g = 2452 exceptional hits are necessary.
Here all sites outside Z and the ordinary fibres are exceptional.

Suppose Q = H f(Y). Then deg f ≤ 127. Arrange distinct regular
translations on each pole. The normalized value f is constant on
each fibre, so at most one regular group per pole can hit.
Even including all other exceptional sites gives at most

    2g + 2448 + 2773 < m

hits there. Consequently 131 whole ordinary fibres must hit. The
monic polynomial R−Df has degree 131, so it is the locator of
a 131-subset T of ordinary indices and has the same values as R at
0, 1 and −1. Conversely every such mask yields one candidate.

## 2. All matching masks lie in the tree family

Index inverse pairs by 1≤j≤127 and let a_j be the occupancy in {0,1,2}. Use
root 64 and children b=j/2,c=128−b of every even j. Write
C_j=(1+z^j)/(1−z^j), U_j=(1−z^j)(1−z^(−j)). These units concern the given
BLS generator. General characteristic transfer is unnecessary.

**Equal sibling occupancies.** The ratio L_T(−1)/L_T(1) is a product of C_j
to powers a_j up to sign. Since C_(128−j)=−1/C_j and C_64^4=1, comparison to
R (equal siblings) and taking fourth powers gives

    product over j=1..63 of (C_j^4)^(a_j−a_(128−j)) = 1.

The vector has squared norm ≤63·4=252. The new 63-dimensional certificate
below forces zero. Since the size is odd the root is a singleton.

**Uniform paths.** The identity L_T(1)^2/L_T(0)=∏ U_j^a_j follows one factor
at a time. Expanding U_j=U_b U_c sends the node occupancy to every leaf
below it. Sibling leaves have equal path sums, so recombine each leaf pair
at its parent. Comparison to R gives

    product over j=2,6,...,126 of U_j^(h_j−7) = 1,

where h_j counts the seven occupancies along either path ending under j.
The squared norm is at most 32·49=1568. The 32-dimensional certificate
gives zero again.

**Phase.** For these masks the products at −1 and 1 have common magnitude
factors and phases (−1)^131 w^J and (−i)^K w^J respectively, for a primitive
512th root w squaring to z, i=w^128, J the signed singleton index sum and K
the sign sum. Indeed positive magnitudes telescope down the tree at a
complex primitive root, and reflection exchanges siblings for the other
pole. Equivalently compare the two products to the reference after clearing
the phase units. The resulting cyclotomic identities specialize in BLS and
the reference values do not vanish. Thus equality at −1 forces J mod 512 and
then equality at 1 forces K mod 4. No converse lifting of a finite-field
coincidence was assumed.

**Certificates.** In each certificate file the entries are a square integer
basis B, weights A, and m₀ dividing p−1. The checker verifies that the
listed field units are 7 raised to (p−1)A_j/m₀ and that 7 is primitive by
complete factorization and gcd tests. Any relation lies in the kernel A·v=0
mod m₀. Its index is m₀ by the gcd check, and every basis row belongs, with
absolute determinant m₀. For dimension 32 the minimum squared Gram–Schmidt
length rounded down is 22,702. A nonzero combination has at least this
squared length by its last nonzero coefficient.

For dimension 63, fraction-free Gram elimination stores diagonal minors D_i
and rows G_ij at step i with D_(−1)=1. They give the squared contribution

    (D_i x_i + sum over j>i of G_ij x_j)^2 / (D_i D_(i−1)).

This is Gram–Schmidt projection since the trailing matrix is the projected
Gram multiplied by the preceding minor. Descend in i, rounding spent costs
down at scale 65536 and taking inclusive integer bounds by square root.
Only zero reaches the bottom in 60,402 nodes. The supplied bases suffice,
independently of the software used to find them. This strengthens the
radius-80 ratio calculation in [opposite-value
separation](bls-opposite-separation.md) for comparison with equal siblings
at this generator.

Count all masks satisfying these conditions, even before the phase
and fibre exclusions. For subtrees below a given node keep the number
of choices by path total and occupied size. Begin with one choice at
(0,0). Combine two ordered subtrees with equal path totals. Choose
one common child occupancy a in 0,1,2, adding a to the common total
and 2a to the sum of sizes. Multiply the counts and use a factor of
four for the signs if a is one. After six levels take path six and
size 130, doubling for the root sign. The number of possible masks
is therefore bounded by

    N = 45676856203697653225156028504558348032.

## 3. Isolating the actual masks by their derivatives

At the positive pole, matching f(1) is equivalent to matching
L_T'(1)/L_T(1), since the locator value is fixed and D'(1)=2. Twice this
logarithmic derivative is 131 plus the sum of d_j C_j, where d_j is 1 or −1
for a singleton and zero otherwise. At the negative pole use the same test
after reflecting absolute indices j to 128−j, preserving signs. This
changes the constant from 131 to −131. Reflection is a permutation of
siblings, fixing the root, and transforms the phase by (J,K) ↦ (128K−J,K).

Let S be the 64 rational coefficients of the signed sum expanded in odd C's
via 2C_j=C_b−C_c. The lattice H₀ is generated by the expansions of the 127
individual C's. Every sibling contribution is in 2H₀ by equal occupancies
and the recursion, and the root is a singleton. Hence the half-difference
with an intended expansion is in H₀. The imported BLS separation excludes a
nonzero such vector of squared norm ≤128 in the evaluation kernel.

It matters that a competing mask need not be among the witnesses retained
in the original palette. For each intended mask we bound the **distance to
any competing orientation** directly. At a node start with incoming
difference w, in units of 1/64, initially zero. Add 64 times the local sign
difference. Send half the result to one child and minus half to the other.
Sum squared final integers over leaves and divide by 16384 to get the
squared half-distance. All halvings are integral by the depth. For a
maximum over unrestricted signs one can try just ±1 at each node because
the squared norm is convex in each sign separately. The maximum is computed
by adding independent child maxima. Seven regular cases need the sharper
recurrence in the function `opt`. It fixes the node occupancy and remaining
path total, tries a common child occupancy, and convolves child sizes by
addition, keeping the largest squared cost at each size. Use root occupancy
one, path seven, total 131. The largest final bound over the 54,272 regular
checks is 127.96875. The table comparison at the filler pole takes the
first colour as reference and gives at most 126.078125. All three colours
have the same formal expansion there, as checked independently.

Recover all equal expansions directly from the 64 integer leaf
coordinates in units of 1/64. At each node try the singletons or
the unique empty or double choice allowed by its occupancy. Subtract
that signed node vector. All descendant coordinates must be divisible
by twice the current step, since the denominators halve at each
generation. Split the residual vector between the two subtrees,
using a common child occupancy and subtracting the current occupancy
from the remaining path target. Check the residual exactly at the
leaves. Finally undo any reflection, filter by size 131, exclude +32
and check the original phase. The recursion is exhaustive.

| Fixed derivative | Counts of admissible alternatives including the original |
|---|---|
| 106 regular masks at +1 | 54,272 cases with one |
| Table at e=1 | 507 cases with three, 5 with eighteen |
| Table at e=−1 | 500 cases with three, 4 with six, 6 with eighteen, 2 with twenty-one |

In each of the last two rows let $\mathcal H$ be the resulting set
of at most 21 masks sharing the filler value h at e. Direct field
evaluation at the opposite pole singles out each table mask uniquely
within this set. Moreover, **at both poles** each of the three
calibration anchors avoids the entire set of corresponding values
of $\mathcal H$. This last test is useful for forcing every site.

## 4. Choosing translations for all labels

Use the regular groups, arithmetic table, extra blocks and common
zeros from [the exact construction](mca-exact-supports.md) §§1–4.
At a test over u with normalized line $\lambda=b+a x$, write
$b+a f_T(u)$ for the prediction of a candidate mask T.

### The special names

On each of the original 1356 tests the line has the form
$\lambda=b+(s+a_0)x$ with b and $a_0$ independent of s. Indeed
subtracting $s x$ from each defining point leaves a constant
label coordinate. For an arithmetic name of colour j with original
value $x_j$, a match at a different value forbids one choice of s.
At the same value the old incidences hold exactly. Excluding all
different-value matches as well as zero slopes and label collisions
costs at most $1356\cdot904N+1356+904^2<p$.

Translate the extra blocks in order. Avoid the predictions of
**every** candidate at all earlier tests for the new names, and the
predictions of every candidate at all new tests for the earlier
names. Also require distinct labels. Every forbidden equality
excludes at most one shift. Even
$5(1613+2773N)+9\cdot1613N<p$.

A block consisting of a pair repeated four times always has either
four hits or none for a fixed candidate and name. In the five-name
block use the original local coordinates
$(a,a),(b,b),(c,c),(a,a+\delta),(b,b+\delta)$ in order A through E.
Choose $\delta$ as in the exact construction with one extra exclusion
$\delta\ne 2c-a-b$. Every line has nonzero slope. A point at one of
the five label coordinates with an altered evaluation cannot lie on
a line through its own name. It cannot lie on two distinct lines
sharing another name either, because their intersection has the
other name's label. Thus the lines through it have disjoint name
sets. At most two can occur, and to supply four hits both must have
multiplicity two. Among ABC, AE and BD the only disjoint pair is
AE and BD. Their intersection has label $(a+b+\delta)/2$,
different from all five by the distinctness conditions and the extra
exclusion. Thus four hits in this block also force exactly the
original incidences.

### The regular names

At each pole u remove **every** regular value attained there by a
mask in $\mathcal H$. This costs at most 21 values per group even
if many witnesses have the same value. The count still exceeds B,

    1710 M − M/2 − 3419·21 > B,
    M = 90140802657788561460829600967711568.

Every anchor remains available in every group. Put the two designated
labels for each of the 106 calibration and propagation masks at
the positive pole, in distinct groups. This is possible since there
are at least 1709 such groups. None of their values was removed,
by uniqueness at +1 and their avoidance of the filler at e. As in
the original proof keep one representative per value, prioritizing
designations, then anchors. Each group retains at least two anchors.
Keep the special names, designations and retained anchors when
trimming to B+1.

Put $P=M+109$. Each group offers at most P names. Adding a group,
avoid matches of every earlier label with all N possible predictions
there. Avoid matches of every new label with any candidate at each
previous group and each of the 2773 tests. Every such equality
fixes the new shift. These conditions also ensure label distinctness
since each previous label is realized at some earlier group or test.
Require distinct regular shifts. The union bound is

    N [3419P + 1613 + P(3419+2773)] + 3419
      = 39571836251714618119538931631978086325921265991187427157902020225960124219739
      < p.

There is one test per regular group for this count because predictions
after dividing by H are constant there.

### Consequences

Every regular replacement must hit its own group. Even all 2448
filler hits would be insufficient without it. Matching the group
then excludes the filler by the deletion rule. Each replacement
thus has exactly t hits and retains the entire group. For the 212
positive designations, matching also forces the original mask.
Each special replacement must hit the entire filler and four
tests in its own block by the preceding bounds. The 904 arithmetic
names are forced to their original mask since both pole values
are fixed. The 709 added names keep their tests.

In a target fit the 212 designations and 904 arithmetic names alone
therefore force a polynomial pair on the ordinary fibres and Z by
[the calibration and characteristic argument](mca-exact-supports.md)
§5. This leaves at most $2m+1$ sites of discrepancy. Since
$t-(2m+1)>k$, every fold approximant with at least t hits agrees
with the fold of this polynomial pair on at least k sites, hence
identically. A nonjoint agreement requires a discrepant hit, where
at most one projective label annihilates the difference. This proves
the stated bound for 1116 labels, even if all target choices are made
afresh after the fit.

For global equality, keep the 1613 special names, two retained
anchors per regular group including the six designated anchors,
and the 206 further designations. These at most 8657 names force
two distinct labels at every remaining site, so the pair agrees
globally. In positive width apply the source restriction columnwise.
Each column has exactly t hits, so a joint set of at least t hits
must equal each of those sets. The target proof applies in each
column, with one discrepant column enough for the one-label bound.

## 5. A quantitative restriction for arbitrary degree-below-k polynomials

Choose a single primitive m-th root ω. Order each pole by multiplication by
ω. Place each regular group and the filler as consecutive runs, with the
other tests and any moved zeros outside those runs. This can be done before
any translations are chosen.

Suppose Q of degree below k has at least t hits on one of the 1116
specified labels and differs from its original polynomial. By §4 it is
outside the quotient class. The rest of this argument applies to any
label once Q is known to be outside that class. Write a=1388 for the moved zeros. Set

    H = (Y−y) J(X)/K(X)

where J locates the a moved zeros and K locates the a+1 holes at y. The
following reductions yield a nonconstant rational function V of small
degree δ (maximum of degrees in reduced form). On each remaining ordinary
fibre all hits are in one level set of V. On each pole run they likewise
belong to one level set, and distinct regular runs of the same pole use
distinct levels.

**Case A, any 128 ordinary fibres.** Let A(Y) be their monic locator in Y.
Interpolate f of degree below 128 with values R/D there. Let E(X) locate the
r missed sites of these fibres. The difference Q−Hf vanishes on the other
k−r points, so

    Q−Hf = A(Y) C(X)/E(X),        deg C ≤ r−1.

The difference is nonzero, hence r≥1. The zeros in Z are away from A and E,
so Q has at most r−1 hits there. Off the selected fibres, at ordinary and
run sites,

    Q/H = f(Y) + A(Y)/(Y−y) · V(X),      V=C K/(E J).

Here δ≤r+a. A nonzero constant V would make Q−Hf a nonzero multiple of
A(Y)J/K, impossible since the holes in K are away from A and J. Zero V
would make Q a quotient polynomial. The coefficient of V is nonzero at the
sites under consideration. Thus each normalized hit specifies its level,
with a distinct level for each regular shift on the same pole.

**Case B, any 127 ordinary fibres and Z.** Define A and interpolate f of
degree below 127 on the chosen ordinary fibres. Let E locate all r misses on
those fibres and Z together. The product AH has degree k−1 and precisely
these k−1 selected sites as its roots. Hence

    Q−Hf = A(Y) H C(X)/E(X),      deg C ≤ r,
    Q/H = f(Y) + A(Y) V(X),       V=C/E.

Now δ≤r and a constant V would be a quotient polynomial explanation. The level property again holds.

Let S count hits on the remaining F ordinary fibres, F=125 or 126
respectively, and h count all exceptional hits outside the ordinary fibres
and Z. Put b=4m+g. The selected fibres and Z together contribute at most
k−1 in A and exactly k−1−r in B. Therefore

    S ≥ b−h   in A,           S ≥ b+r−h   in B.

We prove δ≥196608. Suppose δ≤R₀=196607. Let d be the size of the subgroup
of μ_m stabilizing V under multiplication of its argument. It is dyadic and
divides δ. For example, over the algebraic closure a generic finite value
has δ distinct nonzero preimages since 0<δ<p and the rational derivative is
nonzero. The stabilizer acts freely on these preimages. Every ordinary
level has ≤δ hits.

For a rotation outside the stabilizer, clearing denominators in V(ω^i
X)=V(X) gives a nonzero polynomial of degree ≤2δ. Count ordered pairs of
hits within the same remaining ordinary fibre by the rotation between them.
Stabilizing rotations contribute at most S each and all others at most 2δ
each across the whole grid. Cauchy gives

    S²/F ≤ sum of squared fibre counts ≤ d S + (m−d) 2δ.             (1)

Two bounds on exceptional hits suffice.

* For d≤8 none of the first six positive rotations stabilizes V. Slide a
  length-seven window within each regular or filler run, allowing zero
  padding at both ends. A run of length l gives l+6 windows, and each hit
  occurs seven times. A window with u hits has u≤1+binom(u,2). For
  separation i=1,...,6 there are at most 2δ pairs across these runs, as both
  hits in a run have the same V value. Each pair occurs in 7−i windows. The
  3,420 runs have total length G=3419g+2448=8385836. Including the 2,773
  other sites gives

      h ≤ floor((G+3420·6)/7) + 6δ + 2773.

* For larger d the values on each pole repeat with period l=m/d, wherever
  defined, using the projective value at a pole of the rational function.
  Each index class modulo l can hit only one regular run on its pole because
  regular levels are distinct there. That run contains at most ceil(g/l)
  sites of the class. Counting both poles, filler and all remaining tests
  gives

      h ≤ 2(g+m/d)+5221.

For d≤8 use δ≤R₀ in the first bound. In B use r≥δ before substituting R₀,
so the loss is at most 5R₀ instead of 6R₀. For larger d use the second
bound at the left edge of each interval. The following are lower bounds for
S and for floor((S²/F−dS)/m)−2R₀. The latter expression increases with S
throughout these ranges, and we substitute the right edge for d.

| d | A minimum S | A excess | B minimum S | B excess |
|---|---:|---:|---:|---:|
| 1 through 8 | 14,396,345 | 2,065 | 14,592,952 | 9,712 |
| 16 through 16,384 | 16,245,255 | 46,693 | 16,245,255 | 42,698 |
| 32,768 | 16,769,287 | 12,139 | 16,769,287 | 7,882 |

All excesses contradict (1). For d≥65536, divisibility forces δ≤131072. But
S≥16769415 exceeds 126·131072=16515072. This proves the claimed degree
floor and therefore both miss bounds. In Case A the bound is
196608−1388=195220. In Case B it is 196608. The second check in the
verifier separately loops over every degree below the floor and each dyadic
divisor, using the exact stabilizer correction. It tests 786,394 case
combinations.

## 6. Reproduction

```sh
python3 -B scripts/probes/probe_mca_exact_supports.py
python3 -B scripts/probes/probe_mca_quotient_choice.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaQuotientChoice.lean
```

The [quotient verifier](../../../scripts/probes/probe_mca_quotient_choice.py)
uses the explicit [32-dimensional](../../../scripts/probes/mca_quotient_units_32.json)
and [63-dimensional](../../../scripts/probes/mca_quotient_units_63.json)
certificates. Their entries are integer bases, exponents and moduli.
It checks the discrete logarithms by exponentiation, the Gram data
by exact division and the search by integer bounds. No lattice
reduction software is required. It calls the deterministic phase
and cover generators from the exact-hit verifier. The original
two-pole count and short-vector separation used in §3 are imported
as specified above.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotientChoice.lean)
checks the translation budgets given the mask count, the number of
whole fibres, the rotation and window inequalities from pair counts,
and the degree floor from the stated inequalities. The geometric
reductions, lattice inputs, selection and characteristic argument
are written work.
