# A characteristic obstruction at the written BLS half-rate endpoint

The [two-column test](mca-forced-lift.md) separates small exact
families over BLS and the complex numbers. To reach the full budget,
we can instead encode the characteristic in the intersections of three
families of agreements. In this case a different lift of either the
words or the labels must still solve the same addition equations.

## Statement and scope

Let p be the BLS12-381 scalar prime, n = 2^30, m = 2^22, k = n/2,
and B = floor(p/2^128) = 154095187621958656428822154526901524485.
Use the [pole derivative bound](mca-pole-derivative.md) as specified below.

There exists **one received pair over F_p with B+1 distinct finite
bad labels and B+1 corresponding marked supports of size 553,650,579**,
or **520,091,245 errors**. On the corresponding complex grid, allow
arbitrary new received rows, new distinct projective labels and new
polynomials of degree < k fitting the folds on the marked supports.
Then **both new rows must be global codewords**. Consequently no
simultaneous lift preserving the marks can witness badness, even if it
allows extra hits and tests nonjointness only on larger sets. The same
conclusion holds over any field of characteristic different from p
containing a primitive n-th root. In all cases identify the sites by
powers of a generator, allowing any primitive target generator and
a common dilation. Positive interleaving widths are covered.

This refutes a universal claim that every such family lifts. It does
not show that every violating family fails to lift, or that the maximum
number of bad labels fails to transfer by some other method. The marks
have exactly the specified size, while the full hit sets can be larger.
The same negative conclusion holds if asked to preserve those full hit
sets. The construction is at the written upper endpoint. It gives no
smaller first-failure bound, no first-failure minimality, and no guarantee
under deletion of selected labels or marked sites.

The proof uses three masks whose pairwise overlaps force a common affine
relation in any lift. A small addition table on spare pole sites can
satisfy this relation with distinct labels only in characteristic p. Each
label in the table is attached to its own ordinary group of pole sites
by choosing an affine map with one value prescribed. This is why the
table costs no threshold agreements and consumes no polynomial degree.

## 1. Imported count and notation

Normalize the grid to the n-th roots of unity. Write Y = X^m and
z = 7^((p−1)/256) in F_p. A quotient index j denotes the fibre of
z^j, size m. Take a compatible n-th root 7^((p−1)/n). Reserve the pole
fibres + and − of indices 0 and 128. Reserve also the fibre of index 32,
choosing m−1 sites Z in it with monic locator H. Call its remaining site
the hole. The 253 other fibres will be called ordinary. In any target
field use the corresponding sites to define z, Z and H anew.

For a mask T of 131 ordinary indices put

    L_T(Y) = product over j in T of (Y−z^j)
    D(Y)   = Y(Y²−1)
    f_T    = (R−L_T)/D
    P_T    = Z together with all fibres indexed by T.

Here R is any one locator in the same phase. Common values of the
locators at 0, 1 and −1 make the quotient polynomial, and monicity gives
degree ≤ 127. Each patch P_T has 132m−1 sites.

The only large computation used as input is the written existence of
one phase with masks avoiding index 32 such that the sum of the numbers
of distinct f_T(1) and distinct f_T(−1) is at least

    M = 90140802657788561460829600967711568.

The phase here has even J modulo 512 and odd K modulo 4 in the
convention below. We only need that its locator values are those of
the singleton-root, equal-sibling, path-sum-seven family of size 131.
Changing R translates each pole palette. Use the two-pole section
“Counting both restrictions” of the cited note. It gives

    N  = 23125839625857636375866681264198123520
    E  = 23224916803846013329711220740532994048
    T0 = 255556469576164972033678296527056
    M  = ceil(2((3N−E)/2−T0)/512).

We take N,E,T0 and the accompanying lattice separation result as inputs.
The small checks below start from those inputs. Retain palettes with sizes summing to M,
one mask per value per pole. The two palettes may overlap and may have
different sizes.

Use r = 1710 groups of g = 2452 sites on each pole. Then

    m−rg = 1384
    t = 132m−1+g = 553650579
    n−t = 520091245
    rM−B = 45584922859783669196463127885256795 > 0.

Every mark will be a whole patch P_T plus g sites from the poles and
hole. In particular no patch site is ever sacrificed for an equation.

## 2. Three anchor masks and a cover in any required phase

For each pair of indices ±j, 1 ≤ j ≤ 127, specify either a signed
singleton, both, or neither. In the binary tree rooted at 64 the children
of even j are j/2 and 128−j/2. Start with singletons. At each of 100
and 108 make its two children empty and four grandchildren double.
All affected indices exceed 24 and avoid 32. This gives 131 indices,
equal occupancies for siblings and path sum seven. Prescribe −32 and
the signed seed

    1, −2, −3, 4, −5, 6, −7, 8, ..., −23, 24.

Let J be the sum of signed singleton indices and K the sum of their
signs. For clarity about the field transfer, the products of absolute
values at 1 are fixed over the complex numbers. For
u_j = |1−exp(2πij/256)|, one has u_j = u_(j/2) u_(128−j/2)
at each even j. Expansion to leaves uses precisely the path sums.
Negation permutes siblings, so magnitudes at −1 are fixed as well.
With w = exp(πi/256) the phase factors at 1 and −1 are respectively
(−i)^K w^J and (−1)^131 w^J, by factoring each 1−z^(±j) and
−1−z^(±j). The value at zero is −z^J. Thus equal phases (J mod 512,
K mod 4) suffice. These equalities are polynomial identities modulo
Zeta^128+1, the minimal polynomial of a primitive 256th root
(Eisenstein after translation). They persist at every primitive target
root, including in F_p. This uses only the forward implication from a
cyclotomic identity. We never infer such an identity from a modular one.

There are 90 free singletons. They realize every required phase after
the prescribed signs are imposed. Also, varying signs on the seed
alone can correct any even change of J and even change of K. These are
two finite 512-state checks. Initialize the residue set to {(0,0)}
and at each unsigned singleton j replace it by the union of its two
translates by (j,1) and (−j,−1) modulo (512,4). Both the free list
and the seed attain 512 states, the full class allowed by parity.
The proof is induction on the list, implemented in the phase verifier.

Choose the resulting mask A. Make B' by flipping indices 1,2,3,4
and C by flipping 1,2,5,6 in A. Each flip preserves phase by the
zero signed sum and even cardinality. The three pairwise intersections
are **different** sets of 127 fibres each. For any two distinct
anchors I,J, f_I−f_J has exactly those 127 quotient roots, since
it is nonzero of degree ≤ 127. It follows in every field under
consideration that

    q_I(X) = H(X) f_I(X^m)

has degree < k and q_I−q_J is a nonzero constant times the monic
locator of P_I ∩ P_J. Indeed that intersection has 127m+m−1 = k−1
sites. In particular all three values are different at every pole
site and the hole. We use R = L_A, so q_A = 0.

For later use the following 103 further masks in the same phase cover
all ordinary fibres together with the anchors. In the given order each
mask has at least 128 fibres already covered.

* For odd j from 7 through 23 flip 1,2,j,j+1 from A. Both signs of
  1 through 6 were covered to start. Each step adds two fibres and
  preserves phase. This covers both signs of the seed.
* For each of the 90 free singletons flip that sign from A and correct
  the phase on the seed. Each adds one fibre.
* Replace the modification at 100 by one at 116, keeping 108.
  Separately replace 108 by 116, keeping 100. For each replacement
  take both choices of common sign on the two newly available former
  empty indices, keeping −32 and correcting phase on the seed. The
  double indices from the new modification were already covered.
  Each mask adds at most two fibres.

These extra masks are also valid when the count uses more empty blocks.
They need no count or separation certificate of their own.

## 3. The addition table

Use three disjoint sets of label names a_i, b_j, c_h, always assigned
respectively to A, B', C. A triple (i,j,h) means that at one spare
site these three labels are all tested on their respective patches,
with h = i+j modulo p. Start with (0,0,0). Read the binary digits of
p after the leading one, starting with u = 1. For each bit add

    (u,0,u), (0,u,u), (u,u,2u).

If the bit is one also add

    (2u,0,2u), (2u,1,(2u+1) mod p).

Advance u to twice its value plus that bit. Only the last output wraps
to zero. The 254 doublings and 133 increments give 1029 triples with
388, 255, 388 names respectively, or 1031 in all. Put a triple on
each spare + site, repeating the origin triple to reach 1384. The
maximum numbers of occurrences in each colour are 610, 743, 357.
In particular each name occurs fewer than g times.

Here is the obstruction. Suppose in some field these names take
pairwise distinct scalar values satisfying at every triple

    c_h = α a_i + β b_j

for common nonzero α,β. Subtract the origin equation and define
d_i = c_i−c_0. The two zero-input triples identify
α(a_u−a_0) and β(b_u−b_0) with d_u. Thus d_(2u) = 2d_u.
The extra triples for an increment identify α(a_(2u)−a_0) with
d_(2u) and add d_1 from the initial (0,1,1). Induction along the
prefixes gives 0 = d_0 = p d_1, impossible outside characteristic p.
As an independent check, fixing the two additive origins after
absorbing α,β gives an integer incidence matrix of size 1029.
the independent verifier reduces it by 1028 unit pivots and one pivot of magnitude p.

Conversely for any nonzero α,β with α+β = 1 in F_p, use

    a_i = i/α,    b_j = s+j/β,    c_h = βs+h.

Within each colour the values are distinct. Between colours the slopes
in s are 0, 1 and β, all distinct. Fewer than 1031² bad choices of s
can prevent global distinctness. This proves feasibility without
requiring a special phase.

## 4. The finite-field pair and the marked supports

Use folds U+λW. On each ordinary site x with y = x^m put

    (U,W) = ( H(x) R(y)/D(y), 0 ).

Use (0,0) on Z. Thus on P_T the pair is (q_T,0). On both poles and
the hole we will have W nonzero. A mark based on P_T will fit q_T
throughout. It is nonjoint since any polynomial representing W on it
vanishes at more than k patch sites and would have to vanish everywhere.

Write x_A,x_B,x_C for f_A(1), f_(B')(1), f_C(1). These are pairwise
different. Choose α = (x_B−x_C)/(x_B−x_A) and β = 1−α. Give the
table names their values as in §3. At a spare + site with triple
(i,j,h), solve the two equations

    U + a_i W = q_A,      U + b_j W = q_(B').

Their right sides differ, so W is nonzero. The third equation for c_h
follows by affine combination.

For a group on pole ε, choose an affine injection ℓ(v) = b+d v.
At all its sites set W = H/d, U = −bH/d. Then the label ℓ(f_T(ε))
fits q_T on the group. Include the retained palette of that pole and
all three anchors in each group. Assign each of the 1031 table names
to its own + group, prescribing that its corresponding anchor value
maps to the scalar already chosen for the name. For each of the 103
propagation masks reserve two separate − groups, with no group used
twice, keeping two additional − groups free of propagation. Include
the indicated propagation mask in those two groups.

In a group keep just one mask per distinct evaluation. Prefer the
designated propagation mask, then anchors, then any palette witness.
There is at most one propagation designation per group, so at least two
anchors remain. On + groups and the two reserved − groups all three
remain. Substitution at a tie preserves the number of labels.

To see that all groups can be made disjoint in labels, process the
groups successively, avoiding all previous labels and all reserved table
names except the single intended match. For a prescribed value v0
use ℓ(v) = λ0+d(v−v0). Every other v forbids at most one d per
forbidden image, and exclude d = 0. In free groups use translations
and avoid all table names. There are at most M+4 values per group,
and at most r(M+8) labels overall. The uniform bound

    1+(M+4)(r(M+8)+1031) < p

suffices in both cases. Thus we have at least rM labels.

Initially assign each label its whole patch and its whole group.
Make the following replacements only in the group part of the mark.

1. For each table name include all its spare + sites in place of as
   many group sites. This is possible by the occurrence bounds. At
   most one of the three anchor marks changes in each such group.
2. Take the A label from the first reserved − group and the B' label
   from the second. Include in both marks the 1384 spare − sites and
   the hole, replacing 1385 ≤ g group sites apiece. At each of these
   extra sites solve the two fold equations for the two labels and
   their respective q values. The labels are distinct, as are the q
   values even at the hole, so W is nonzero. The hole has never been
   used as an ordinary site or a common zero.

Now every pole site and the hole have at least two distinct anchor
labels testing them. Each anchor patch has many distinct labels, and
each propagation patch has at least two. Keep all these mandatory
anchor and propagation labels, at most 8r in total, then fill to
exactly B+1 from the remaining labels. This preserves all equations.
Every mark has exactly t sites. A pair of distinct bad labels could
not have identical marks, since then the two fits would jointly
represent both rows there.

## 5. Why even a joint fit on every mark forces global rows

Work in a target field as in the statement, with any distinct
projective labels. For a scalar pair of received rows, two different
labels fitting on a whole patch force a polynomial pair of degree < k
there by solving their two linear equations. It is unique by the patch
size. Call the three pairs F_A, F_B, F_C for the anchors. Any fold
using one of those patches has its polynomial fixed by that pair.

The difference of two pairs vanishes on the intersection of their
patches. By the k−1 overlap calculation each such difference is a
constant vector times the corresponding q difference. The polynomials
q_(B')−q_A and q_C−q_A are linearly independent because their root
sets differ. Subtracting the two differences and comparing with the
third shows the three vectors must be equal. There is therefore a
constant vector v and polynomial pair F such that

    F_I = F + v q_I      for all three anchors.

Suppose first that v is nonzero. Complete v to a basis v,w of the
two-dimensional row space. At a table site write the received pair
minus F there as u v + b w. A label is a covector L, and fitting
anchor I means

    (u−q_I)L(v) + b L(w) = 0.

If b = 0 at least two labels have L(v) nonzero and hence demand
different values of u. Thus b is nonzero and no participating label
can annihilate v. All table labels now have distinct finite coordinates
L(w)/L(v) in one common chart. At this site those coordinates are
(q_I−u)/b. The q values are H times the three fixed evaluations at +,
so these coordinates satisfy exactly the relation of §3 with α,β
computed anew in the target field. Both coefficients remain nonzero.
Section 3 forces characteristic p, a contradiction.

Thus v = 0 and the rows equal F on the anchor union. Each propagation
patch has its own polynomial pair by two labels. It shares at least
128m = k already covered sites with F, forcing equality. By §2 this
proves equality on every ordinary fibre and Z. At each remaining site
two distinct anchor labels test F there, so the received pair equals
F there as well. Both rows are global codewords. A fold polynomial
fitting at least k sites is now uniquely their corresponding combination.
No additional hits can produce nonjointness.

For interleaving, repeat the source pair in every column. Projection to
one column proves nonjointness. In the target apply the scalar argument
separately to every column with the same labels. Scaling the grid is
an invertible substitution preserving all degree bounds.

## 6. Which marks matter?

Keep the same BLS pair and the same $B+1$ label names. For each name
in the addition table, replace its mark by its patch and its **whole
original group**. Leave the other marks unchanged. These are again
size-$t$ subsets of the same hit sets, since the original group already
gave hits. This second marked family lifts to the complex numbers.

Indeed keep the masks and use the ordinary-site and common-zero formulas
of §4 over the complex numbers. Evaluations distinct at a pole modulo
$p$ remain distinct over the complex numbers, since equalities in the
cyclotomic ring with 2 inverted reduce to equalities in BLS. Generic
affine maps for the finitely many groups separate the target labels.
Solve for the two reserved labels on the spare negative-pole sites
and the hole as before. No mark now tests a spare positive-pole site.
Each mark still includes group sites with nonzero second row. Thus
changing just the choice of marked hits removes this obstruction.
A transfer of existence that chooses its own supports remains possible.

## 7. Reproduction

```sh
python3 -B scripts/probes/probe_mca_characteristic.py
python3 -B scripts/probes/probe_mca_characteristic_minor.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaForcedLift.lean
```

The [phase verifier](../../../scripts/probes/probe_mca_characteristic.py)
checks the integer margins, table, all 512 phases, pairwise overlaps and
propagation. Three phases get direct BLS locator and arithmetic tests.
The [independent minor verifier](../../../scripts/probes/probe_mca_characteristic_minor.py)
builds the table by right-truncating p. It checks the determinant by
exact sparse elimination and verifies the three locator values on 106
masks in one phase directly in the integral cyclotomic ring. It checks
the fold equations and distinctness in BLS for that phase, including
separation at the hole.

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaForcedLift.lean)
proves the normalized edge identity and the characteristic implication
by strong induction on binary prefixes. The realization by agreement
sets and the imported palette count remain written arguments with
integer certificates. The small checks do not re-enumerate the large
palette. The three-mask obstruction works in every admissible phase.
Only the number of available labels requires that count.
