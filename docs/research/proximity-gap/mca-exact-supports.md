# Exact hits can force the characteristic at the BLS half-rate ceiling

Let p be the BLS12-381 scalar prime, B = floor(p/2^128), n = 2^30 and
k = 2^29. Take any smooth grid of size n in the field of p elements.

**Claim.** There exist two received rows, B+1 distinct finite labels
and a specified polynomial of degree below k for each fold such that

* every polynomial agrees on **exactly 553,650,579 sites**, and the
  corresponding set is nonjoint,
* every site belongs to at least two of these sets,
* in every other characteristic admitting a primitive n-th root, every
  simultaneous fit on those sets forces **both received rows to be global
  codewords**.

In the last assertion, match positions by powers of generators. Allow
any new generator, common dilation, new distinct projective labels,
new polynomials and new rows. Extra target hits are allowed. The result
holds in every positive width. It gives a written obstruction at
**520,091,245 errors**, using the two-pole count and short-vector
separation from [the pole derivative calculation](mca-pole-derivative.md).
Those large computations are inputs.

## Why exactness matters

The [earlier table](mca-characteristic.md) encodes addition on extra
sites. Deleting the table hits in favour of whole groups can erase the
equations. A lift that gets to choose the required number of hits within
each source agreement set could do exactly that. Here there is only one
choice for each designated polynomial.

Two changes make this work. First, an addition chain with no name used
more than four times lets the names share all but four of their extra
hits. Second, the common zeros of the polynomials can move between
reserved fibres. We move them from a fibre where the three colours can
be distinguished onto sites where they cannot. This leaves space to
cover *every* position twice without giving any name a fifth test.

This does not prove uniqueness of the source approximants. Replacing
them, selecting another violating family, permuting sites arbitrarily
or transferring only the optimum remain different questions. The
numerical bounds are unchanged.

## 1. Budget and patch geometry

Normalize the grid by its common dilation as in [the earlier construction](mca-characteristic.md). Here p is the BLS scalar prime,
B = floor(p/2^128), n = 2^30, m = 2^22, k = 128m, r = 1710 and g = 2452.
Write Y = X^m, z = 7^((p-1)/256), D = Y(Y²-1). The poles are Y = ±1.
Write y = z^32. After choosing the sign e below let the monic H
have simple roots Z consisting of m−1389 sites over y and 1388 sites
over e. In the target make the same choices by index. Thus |Z|=m−1.
The other 253 fibres are ordinary. For a 131-index mask T, let

    L_T = product over j in T of (Y-z^j)
    f_T = (R-L_T)/D,        q_T = H(X) f_T(X^m)
    P_T = Z union the 131 fibres of T.

Use signed indices ±1 through ±127, excluding +32. All our masks have
the same phase (J mod 512, K mod 4) of signed index sum and sign sum.
They have a singleton root 64, equal sibling occupancies in the tree with
children j/2 and 128-j/2, and occupancy sum seven on every path. Thus the
three values of L_T at 0 and ±1 are fixed by the phase, by the path product
identity in §2 of `mca-characteristic.md`. The identity holds in every
target by reduction modulo X^128+1 in the primitive root variable.
Use any one such locator for R. Then deg f_T ≤ 127 by monicity and
deg q_T < k. On ordinary sites take (U,W) = (H R/D,0), and on Z use
(0,0). Every q_T hits exactly P_T among these sites for every finite fold
U+λW. Each needs g more hits to reach t = 132m-1+g = 553650579.

Take the certified single phase with retained pole palette sizes adding to

    M = 90140802657788561460829600967711568.

Each value has a witness with at most seven empty and nine full sibling
blocks. Call the smaller palette's pole e (either sign) and the other
pole -e. Keep r-1 ordinary groups of g sites at e and r at -e. Before
further deletions the count exceeds B by at least

    rM - M/2 - B = 514521530889388466048327401401011.

Before placing the zeros the available sites number 3836 at e
and 1384 at -e. After placing them we have 2448 over e, 1384 over
-e and 1389 over y. The point of
losing one group is that 2448 sites at e can serve every table name at once, with W = 0. Only four tests per name need to separate labels.

## 2. Three masks with a common evaluation and a separated evaluation

Write C_j = (1+z^j)/(1-z^j). In a fixed phase, f_T(e) is an affine
function with nonzero slope of the sum of 1/(e-z^j) over T, since
D'(e)=2. For e=1, twice that sum is 131 plus the signed singleton sum
of C_j. Use 2C_j = C_b-C_c at children b,c. For e=-1 the corresponding
sum doubled is -131 plus the same signed sum with j replaced by 128-j
on absolute indices.

For e=1 take the six disjoint seven-node subtrees with parents
36,44,52,100,108,116, each listed as parent, children, then grandchildren
in tree order. On an ordinary subtree use singleton signs

    -  - +  + - - +

and on a modified subtree use positive parent, empty children, double
grandchildren. Use the following pairs of modified parents to make three
masks, denoted T0,T1,T2.

    (36,116)      (44,108)      (52,100)

The change in signed orientations at parent j is (2,1,-1,-1,1,1,-1).
Its C sum vanishes by the recursion, and it changes (J,K) by (2j,2).
Each pair has the same parent sum. For e=-1 replace absolute indices i
in the six subtrees by 128-i, retaining signs. This swaps siblings, leaves
the occupancy conditions intact, and transforms (J,K) to (128K-J,K) on
these nodes. In both cases prescribe -32 and use identical singleton
signs on the remaining free indices to reach the required phase.
Starting from residue (0,0), add either (i,1) or (−i,−1) for
each remaining index i, keeping one completion per result. This reaches all 512 allowed residues
on the 84 free indices for each case. This gives

    f_T0(e) = f_T1(e) = f_T2(e) = h.

At -e put x_j = f_Tj(-e) for colours j = 0,1,2. These are pairwise
distinct at BLS. In every admissible target they cannot all coincide.
Here is a short integer certificate independent of the large lattice.
For each signed index i set d = 128/gcd(i,256). For a sign u = ±1,

    2/(u-z^i) = u sum_{a=0}^{d-1} (u z^i)^a

because d is even and z^(id) = -1. Form the three doubled sums at -e
modulo z^128+1, ignoring the common free indices. The odd parts of
the absolute norms of their pairwise differences in cyclic order are

    3706098383855477888569066794413952001
    214378083206800337599468938843880602593281
    4579937329576774398276408998492161.

They are the same for both sign choices, each below p with gcd one.
`test_norms` computes the norms by replacing A(z²)+zB(z²) by
A(y)²-yB(y)² in the half-size ring until reaching an integer. A vanished
difference at a primitive target root makes the corresponding norm zero
in that field, by this factorization. Characteristic two cannot contain
the required root. This also independently checks equality at e.

## 3. A bounded-degree addition table

Names are pairs (colour, residue mod p). A triple lists one residue in
each colour and sums to zero modulo p. In a target consider the equations
that the three assigned scalars sum to zero, requiring distinct values
within each colour. Start with (0,0,0) and all six permutations of
(1,-1,0). Subtract each colour's origin. The six equations force all
three copies of 1 to have a common value d ≠ 0 and all copies of -1
to have value -d. For i = 0 through 253 include the three permutations
of (u,u,-2u), u = (-2)^i. Induction gives value (-2)^i d in every
colour through i = 254.

To close the chain without overusing an origin, make two lists in
increasing exponent order. P starts with -1, then contains (-2)^i for
each set odd bit i of p below 254, then two more copies of (-2)^253.
Q contains (-2)^i for the set even bits 2 through 252. Thus P and Q
have lengths 68 and 67 and sum(P)-sum(Q) = -p. Start at r = P[0].
Feed P[1],Q[0],P[2],Q[1],... in order. At each step add a triple with
entries r, input x, and s = -r-x, then replace r by s. The last integer
is -p and its residue is the origin. In the target this gives p d = 0.

For precision, start r in colour 0. On each step choose the largest
colour different from the current one for x, with two rules. For
(-2)^253 also exclude colours already used for that input. At step 132
(numbering from 1) put the input in colour 0. Use the remaining colour
for s and carry it forward. `addition_table` checks distinct intermediate
residues and the resulting 903 triples on 904 names, with degrees
1,2,3,4 occurring 3,135,628,138 times. Independently, `minor`
removes two origin columns and performs exact integer elimination on
the incidence matrix. It finds 901 unit pivots, one pivot of absolute
value p, and one redundant row.

Repeat triple 10 (zero-based in the script) once. The deficits to degree
four in the three colours are now 384,388,132. Use 452 additional pairs.
At each step take the two largest remaining deficit lists, breaking ties
by increasing colour. Pop the last residue from the first and the first
compatible residue from the second. Compatibility of u,v means the third
colour has no name of residue -u-v. The lists use first occurrence order
in the original table, repeating a name by its deficit. `complete_pairs`
checks this finishes, with every name tested exactly four times. This uses 1356 sites at -e.

## 4. Realization and exactness

Let c = (x_1-x_2,x_2-x_0,x_0-x_1). For a name (j,i) choose

    λ(j,i) = s x_j + i/c_j.

Choose s to keep all 904 labels distinct. Each cross-colour pair excludes
one value, and within colours distinctness is automatic. At any triple
the weighted sum with coefficients c vanishes, so the three labels
are an affine function of x_j with nonzero slope. At a pair the two
labels determine such a function. The third colour could hit only for
the missing residue -u-v, excluded above. For a function λ = b+a x
put W = H/a and U = -bH/a at the site. At 2448 sites of e use
(U,W) = (Hh,0). Thus all table names get those sites and exactly four
of the 1356 tests.

### Covering the remaining sites

At y the values of the three colours are again distinct over the source
field. The verifier evaluates the three products on the prescribed 47
indices modulo p. The 84 remaining choices multiply them by one common
nonzero factor, so this check covers every phase.

On y use 345 pairs of new names and on -e use seven such pairs, all
of colours 0 and 1, repeating each pair on four sites. On the last
nine sites of y use five names A,B,C,D,E of colours 0,1,2,0,1.
With a,b,c the three evaluations at y, give them local labels

    a, b, c, a+δ, b+δ

where δ makes all five distinct. Use ABC twice, AE and BD twice each,
and CD, CE, DE once each. Every name has degree four. In the plane
of evaluation and label, ABC is collinear. No other triple with three
different colours is collinear. Moving just A or B vertically breaks
the line, and moving both by the same nonzero amount gives a parallel
line missing C. Thus no test has an unintended hit within its block.

Translate all labels within each new block by a common constant,
updating the affine function for each site. Avoid previous labels and
the predicted label for each of the three colours at every previous
test. Also keep the predicted labels at the new tests away from all
previous names. For the second direction the intended labels were
already protected, and only the distinct pair tests can add an extra
prediction, at most five in a block. Even

    5 (1613 + 3·2773) + 7·1613 < p.

In all, 1613 special names use 2773 tests, with 906 triples and 1867
pairs. They share the same three masks. Every special name has exactly
2448+4 additional hits before setting the regular groups.

### Protecting the regular groups


For the regular groups remove any witness mask with evaluation h at e
from both palettes. The loss per group is at most

    L = 2000708054028772179968.

To see this, fix all occupancies and all nonleaf signs. Two such masks
of the phase with equal evaluation at e have half-difference of their
signed leaf vectors in the evaluation kernel with squared norm ≤ 64.
For e=-1 the coordinates are just permuted. The odd basis vectors lie
in H_0 of `mca-pole-derivative.md`, so its certified separation through
squared norm 128 implies the signs agree. Count all skeletons ignoring
phase and exclusion. Start at depth zero with state (path sum, empty
blocks, full blocks) = (0,0,0) of weight one. Combine two ordered
equal-path states by adding block counts and choosing their common
child occupancy 0,1,2. Add that occupancy to the common path and
record this block as empty or full if appropriate. Multiply the two
weights, with factor four for singleton children above leaf level only.
Keep the caps seven and nine. After six levels take path six and full
minus empty two, doubling for root sign. This gives L in `budget`.
Even charging all groups leaves

    rM - M/2 - 3419 L - B = 514521524048967629323955318090419.

Use also the 106 calibration and cover masks of §2 of
`mca-characteristic.md`. The deterministic choices in `test_masks` check
all 512 phases and both e, verifying that none evaluates to h at e.
They check intersections and the 128-fibre propagation order. In brief
the seed 1,-2,-3,4,...,-23,24 and modifications at 100 and 108 give
the first anchor. Flip 1,2,3,4 and separately 1,2,5,6 for the other
two. Then cover both signs of the seed by further four-flips, flip each
free singleton correcting phase on the seed, and move each modification
in turn to 116 using both signs on released indices.

In every regular group include the palette of that pole and the three
calibration anchors. Designate two distinct groups per further cover
mask, never more than one designation per group. Keep one witness per
evaluation, preferring the designation then anchors, leaving at least
two anchors per group since their evaluations are pairwise distinct by
the overlap argument below. This costs no palette cardinality. Use
translations λ = b+f_T(u) on a group at u, with W = H, U = -bH.
When choosing b, protect the entire pool of masks from both palettes,
the cover and the three special masks. Make the translated evaluations of the pool
disjoint across groups and disjoint from all special labels. Also avoid
all values (q_T-U)/W for the pool at every one of the 2773 tests. This is possible since the
pool has size ≤ M+109 and even

    (M+109) [3419(M+109) + 1613 + 2773(M+109)] < p.

Thus no regular name hits a foreign group or any extra site, and no
special name hits a regular group. No regular mask hits the common filler.
Retain all special labels, calibration anchors and designated cover labels
and trim the regular labels to exactly B+1 total. Every full hit set
for the assigned polynomial now has exactly t sites. On each, W vanishes
on the whole patch and is nonzero somewhere else. This proves nonjointness.
Each anchor can be retained twice using groups without designations.
On ordinary sites the calibration and cover masks supply at least two
labels per site. On Z every patch contributes, on the filler all special
labels contribute, and every regular group or test has at least two labels.
These exhaust the grid since

    253m + (m−1) + 3419g + 2448 + 2773 = 256m.

## 5. Target obstruction

In a simultaneous fit, two labels per calibration patch determine a
unique polynomial pair there. Each pair of the first three patches
intersects in Z plus 127 fibres, exactly k-1 sites. Each q difference
is nonzero, has degree below k, and vanishes there, so the corresponding
pair difference is a constant vector times the q difference. The three
intersection sets differ. Two independent q differences and subtraction
of the third force a single common vector v. Hence for some polynomial
pair F the three pairs are F+v q_T. This proves the asserted calibration
anchor separation at both poles. At either pole choose a point
outside Z. No such difference can vanish there, as it already has k−1 roots
in the intersection. Dividing by H gives the desired separation.

On their ordinary union the received rows are F+v H R/D, and on Z
they are F. Each further cover patch has two labels and at least k
already calibrated ordinary sites, so its pair must be F+v q_T too.
This extends the formula to all ordinary sites. In particular every
table label has its fold polynomial fixed by its patch.

Suppose v is nonzero. Fix w completing v to a basis, once for all
sites. Denote the covector of a projective label by L. At a triple write the received pair minus F as
a v + b w. For its covectors L the equations are

    (a - H x_j) L(v) + b L(w) = 0.

The three target x_j cannot all coincide by §2. If exactly two coincide,
b must vanish because the two corresponding labels are distinct. The
third colour must then annihilate v at every triple, impossible since
that colour has multiple distinct labels. If all are distinct, b cannot
vanish and all participating labels have finite coordinates L(w)/L(v)
in one common chart. They equal (H x_j-a)/b at that triple. The chart is injective because the
two basis coordinates determine the covector up to scale. Multiplying
by the respective nonzero c_j computed in the target gives the zero-sum
equations of §3 with distinct values within colours. This forces
characteristic p. All 904 arithmetic names occur in those triples.

In other characteristics v is therefore zero. Every fitted polynomial
is its fold of F since each patch has at least k sites. Two distinct
labels at each marked site force equality of both rows with F throughout the grid.

In arbitrary positive width, repeat the source in every column and
apply this argument to each column of a target fit.

The target conclusion needs only a small part of the B+1 supports.
Keep two anchor names per group, ensuring each anchor is represented
twice, two designations per further cover mask, and all special names.
This is at most 2·3419 + 206 + 1613 = **8657** supports. Their marks
alone force the global pair. The rest of the family is needed for the
source counting threshold.

## 6. Checks and limits

```sh
python3 -B scripts/probes/probe_mca_exact_supports.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaExactSupports.lean
```

The [integer verifier](../../../scripts/probes/probe_mca_exact_supports.py)
checks the elimination, the degree-four completion, the norm calculation,
all phase completions and the loss bound. For one phase of each pole
choice it evaluates every one of the 1613 labels at all 2773 tests,
after removing the nonzero site factor H. The construction for other
phases uses the avoidance inequalities. It does not rerun the large
pole count, enumerate the grid or list B+1 labels.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaExactSupports.lean)
checks the affine elimination, the two-label implication, the exceptional
colour step, the origin and signed addition identities and the site and
margin arithmetic. The polynomial construction, the finite certificate
and its application to the MCA predicate are written arguments.
