# A sharp large-seed loss over a scalar alphabet

For a field $F$ of order $q\ge 19$ and characteristic at least five,
there is an ordinary scalar linear code $C\le F^{3(q+1)}$ at radius
three errors and a uniform two-input generator $G$ with exactly $q+1$
seeds such that

$$
\varepsilon_G(C)=\frac{q}{q+1},\qquad
\varepsilon_G(C^{\bowtie 2})=1.
$$

The [Lean theorem](#the-scalar-theorem-in-lean) covers $q\ge23$.
The [order-19 case](#the-last-field-order-by-a-finite-calculation) uses a
written argument and exact enumeration. At order 17 the same scalar
construction has error one. The elementary proof below starts at order 37.

This attains the width-two factor $(q^2-1)/(q^2-q)$ of
[Jo, Theorem 4.2](https://eprint.iacr.org/2026/891) and shows why the
$q$-seed equality theorem cannot hold for all $q+1$-seed generators.
The assertion concerns the worst error over **all** inputs for the given
code. A failure of one particular row-combination method would be weaker.

The example uses the whole projective line of coefficients. Removing
the seed at infinity gives an affine-line generator whose scalar error
here is already one, by reparametrizing the extremal scalar pair below.
There is no counterexample to [affine equality](operational-lossless-lift.md).
The constructed code is not asserted to be Reed–Solomon. This result
settles a generator question independently of the prize radii.

## A syndrome description of the operational event

For a parity check $H$ with kernel $C$, let $K_E$ be the span of its
columns indexed by $E$. A word $u$ agrees with some codeword on $E^c$
if and only if $Hu\in K_E$, by subtracting an error supported on $E$.
Thus for a pair with syndromes $u,v$, a seed $[a:b]$ is bad exactly when
some $|E|\le3$ satisfies

$$
au+bv\in K_E,\qquad U:=\langle u,v\rangle\not\subseteq K_E.
$$

All sizes from zero through three matter. For two output rows, membership
must hold in both rows for **the same** $E$, with at least one individual
input row failing membership there. If $\dim U\le1$ at most one seed is
bad. Otherwise the seeds are precisely the projective points of $U$, and
any one nonjoint $K_E$ accounts for at most one of them.

## Three columns per projective direction

Write $V=F[X,Y]_2$ for the three-dimensional space of homogeneous quadratics.
Index the seeds and the coordinate blocks by $I=F\cup\{\infty\}$.
Use $L_i=X+iY$ for $i\in F$ and $L_\infty=Y$. The generator outputs the
two coefficients of $L_i$. Put $W_i=L_i F[X,Y]_1$, a plane in $V$.
Distinct $W_i,W_j$ meet in $F L_iL_j$.

The syndrome space is $F^I\oplus V$. With $e_i$ the $i$-th coordinate
vector of $F^I$, take the columns of block $i$ to be

$$
(e_i,0),\quad(e_i,A_i),\quad(e_i,B_i),
$$

where

$$
(A_i,B_i)=
\begin{cases}
(L_i L_{i+1},2L_i L_{i+2}) & i\in F,\\
(YX,2Y L_1) & i=\infty.
\end{cases}
$$

The three columns span $F e_i\oplus W_i$ since $A_i,B_i$ are independent.
Consequently $H$ is onto. We call the first $q+1$ syndrome coordinates
the tags. A representation with all tags zero must have coefficient sum
zero in each block separately.

Let $D$ be the set of projective directions of all $A_i,B_i,B_i-A_i$.
Every direction has **two distinct** linear factors. Indeed in a finite
block the three directions are $L_i L_{i+c}$ with $c=1,2,3$, and at
infinity they are $Y L_0,Y L_1,Y L_2$. Moreover any two-dimensional
subspace of $V$ contains at most **nine** of these directions. A nonzero
linear equation with coefficients $r,s,t$ in the basis $X^2,XY,Y^2$
evaluated on the family for $c$ gives

$$
r+s(2i+c)+t i(i+c)=0.
$$

This is a nonzero polynomial in $i$ of degree at most two, giving at most
six finite-block directions in total. Add at most three at infinity.

## The lower witnesses

Use zero tags throughout. For width two take the two input syndromes
to be $(X^2,XY)$ and $(XY,Y^2)$ across the two output rows. Their
combination is $(XL_i,YL_i)$. Erase the three coordinates of block $i$.
Both rows are explained there, while the original four quadratics span
$V$ and cannot all be in $W_i$. Thus all $q+1$ seeds are bad.

Keeping only the first output row gives the scalar pair $X^2,XY$.
Every seed except $i=0$ is witnessed by its own block, since
$W_0\ne W_i$. This gives at least $q$ bad seeds.

## The upper bound for every scalar pair

Suppose $U$ has dimension two. Write $m$ for the number of tags whose
restrictions to $U$ are nonzero functionals. Each of these vanishes at
exactly one projective point of $U$. Work with a representation on
$E$ after deleting columns with zero coefficient. This can only shrink
$K_E$, so nonjointness persists.

**No active tags.** A nonzero point has to use at least two columns
in a single block. With at most three columns, all of them must then be
in that block. Its zero-tag span is either $W_i$ or a side direction in
$D$. A side lies in two different planes $W_i,W_j$, so at least one
of these planes also witnesses the same event. It therefore suffices to
count the intersections $U\cap W_i$ for which $U\ne W_i$.

If $U=W_i$ for some $i$, there are at most $q$ such intersections. Otherwise
write $U=\ker h$ for $0\ne h\in V^*$. There is a linear form $L$ with
$h(L^2)\ne0$ since the squares of $X,Y,X+Y$ span $V$ in odd characteristic.
The functional $M\mapsto h(LM)$ has a nonzero kernel vector $M$ independent
of $L$. Thus $LM\in U$ lies in two different $W_i$, making two of the
$q+1$ intersections coincide. This again gives at most $q$.

**One active tag $i$.** Set aside the one point where this tag vanishes.
A representation contained in block $i$ uses one of seven nonempty
subsets, each accounting for at most one bad point. In the only remaining
case, one column $(e_i,v)$ is used together with two columns of another
block. For tag value $a$ and quadratic component $z$, consider the map

$$
R_v: U\longrightarrow V,\qquad (a e_i,z)\longmapsto z-av .
$$

The two other coefficients sum to zero, so $R_v$ takes the given point
to a nonzero multiple of a side in $D$. If $R_v$ has rank at most one,
its whole image lies in this side, forcing the whole plane $U$ into
$K_E$ and contradicting nonjointness. In rank two the map is injective
and its image contains at most nine sides. There are three choices of $v$.
Hence at most $1+7+3\cdot9=35\le q$ points are bad.

**Two or three active tags.** Set aside their at most $m$ exceptional
points. All remaining representations require a column from each active
block and have no room for two columns of an inactive block. For two
blocks, the number of possible supports is $3^2+2\cdot3\binom32=27$.
For three it is $3^3=27$. This gives at most $m+27\le30$ bad points.

**At least four active tags.** Each bad point must be a zero of at
least $m-3$ active tags. Counting tag zeros bounds the number of bad
points by $m/(m-3)\le4$. This finishes the worst-case scalar upper bound.

## Checks and scope

The [exact verifier](../../../scripts/probes/probe_conic_generator.py)
constructs actual received words and codeword explanations. Run
`python3 -B scripts/probes/probe_conic_generator.py`. For each test prime
it enumerates every erased subset of size at most three and every
two-dimensional subspace of $V$. For nonzero tags it checks the uniform
counting bounds with the measured maximum number of side directions.
It does not enumerate every received word.

| $q$ | Erased subsets | Planes in $V$ | Maximum sides per plane | Bad seeds, widths one and two |
|---:|---:|---:|---:|---:|
| 37 | 247,020 | 1,407 | 7 | 37 and 38 |
| 41 | 333,502 | 1,723 | 7 | 41 and 42 |
| 43 | 383,439 | 1,893 | 7 | 43 and 44 |

This is a written argument with exact finite controls. A two-coordinate
**vector alphabet** variant drops all tags, uses the syndrome map
$(v_i)\mapsto\sum_i L_i v_i$ for linear-form symbols, and erases one
symbol. Then the no-active-tag argument already gives the same sharp
ratio over every odd finite field. The three-column construction above
addresses the additional supports introduced by a scalar alphabet.

## The module example in Lean

For the vector-alphabet variant, Lean proves the error separation over
every odd finite field. The proof uses the full operational definition,
including supports that omit no sites and pairs of rank below two.

* [Geometry](../../../ArkLib/Research/ProximityGap/Frontier/ConicGeneratorGeometry.lean)
  rules out a bijection from the quadratic incidence map in odd characteristic.
* [The module code](../../../ArkLib/Research/ProximityGap/Frontier/ConicGeneratorCode.lean)
  turns projected agreement into the incidence event and computes its maximum.
* [Sharpness](../../../ArkLib/Research/ProximityGap/Frontier/ConicGeneratorSharpness.lean)
  constructs an interleaved witness at every seed and proves equality in
  the Jo26 bound.
* [The operational statement](../../../ArkLib/Research/ProximityGap/Frontier/ConicGeneratorOperational.lean)
  uses the [common generator bridge](operational-generator-lossless.md)
  and installs the finite sampler inside `canonical_sharpness`.
* [The characteristic boundary](../../../ArkLib/Research/ProximityGap/Frontier/ConicGeneratorBoundary.lean)
  proves that the same base code already has error one in characteristic
  two. Squaring permutes the finite field, so the quadratic map can cover
  every projective direction.

The scalar alphabet above adds private tags to the syndrome and permits
three erased coordinates. Its extra mixed-support argument is separate
from these module-alphabet proofs.

## The scalar theorem in Lean

For **every** finite field of characteristic at least five and order
$q\ge 23$, the
[scalar theorem](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicSharpTwentyThree.lean)
proves the two asserted errors using `CoreDefinitions.mcaError`.
Its name is `ScalarConic.Sharp23.canonical_scalar_sharpness_of_char_ge_five`.
The field is the alphabet, the length is $3(q+1)$, the error fraction
is $1/(q+1)$ and the sampler is uniform on the projective line.
The theorem takes a supremum over **all** input pairs. The same module
proves literal equality in the width-two factor. The
[event equivalence](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicEvent.lean)
keeps the nonjoint condition on the very support used by the projected row.

Here is how the proof sharpens the earlier elementary estimate.

| Active tags | Upper bound on bad seeds | Reason |
|---:|---:|---|
| 0 | $q$ | [Two distinct factors](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicZeroTag.lean) reduce to quadratic incidence. |
| 1 | 23 | [One nonjoint full block](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicOneTagSharp.lean), three sets of at most seven sides, one tag zero. |
| 2 | 16 | [Two enlarged covering spaces](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicTwoTagPlanes.lean) leave fourteen candidates and two tag zeros. |
| 3 | 21 | [Nine slices](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicThreeTagsSharp.lean) each contain at most two eligible columns, plus three tag zeros. |
| $\ge4$ | 4 | [Count zeros of the tag functionals](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicCounting.lean). |

For one tag, the [seven-side estimate](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicSides.lean)
uses the same plane equation as above. If $t\ne0$ at most one infinity
side contributes, in addition to the six finite ones. If $t=0$ the
finite equations are linear or nonzero constants. If the whole input
plane lies in the full active block space, discard the joint full support
and nine same-block mixed labels. This gives at most twenty bad seeds.

For two tags, a two-column witness can be extended to a nonjoint
three-column witness. The two candidate extensions intersect in the
original span because the three columns of a block together with a
single foreign column are independent. For each choice of the doubled
block at least one foreign singleton gives a nonjoint four-column space
containing three of the eighteen possible three-column spaces. Counting
this space once saves two candidates per doubled block. These larger
spaces are used solely for the upper bound.

The [order-seventeen proof](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicBoundarySeventeen.lean)
shows that the same scalar code has **error one** over $\mathbb F_{17}$.
Take syndromes $(e_9,(0,13,11))$ and $(0,(1,10,0))$. For each of the
eighteen seeds a sparse solution and a separating linear functional
certify both membership and nonjointness. Lean checks all certificates
and proves `ScalarConic.canonical_scalar_error_f17` on the operational API.

## The last field order by a finite calculation

Under the same characteristic restriction the only field order between
17 and 23 is 19. The following written argument with exact enumeration
extends the scalar result to $q\ge19$. The end-to-end Lean proof above
starts at 23.

For three active tags, assume the input syndromes span a plane $U$.
A rank-one pair has at most one bad seed and a zero pair has none.
If the tag map on $U$ has rank one, the three exceptional tag zeros
coincide. The eighteen-support bound therefore gives at most nineteen
bad seeds. If the tag map has rank two, use independent tags $a,b$.
Write the third tag as $ca+db$ and the quadratic as $aP+bQ$. Fixing
a vertex $v_3$ in the third block, a nonexceptional seed requires

$$
a(P-cv_3-v_1)+b(Q-dv_3-v_2)=0.
$$

Both residuals must be nonzero, since either one vanishing forces both
to vanish and the support would be joint. In the two translated
triangles no direction contains all three vertices. Matching **nonzero**
proportional vectors thus gives a disjoint union of complete bipartite
graphs with parts of size at most two on each side. The
[three-by-three grid lemma](../../../ArkLib/Research/ProximityGap/Frontier/ScalarConicNonzeroGrid.lean)
bounds the edge count by $2\cdot2+1=5$. The three choices of $v_3$ and
three exceptional zeros give at most eighteen bad seeds. This proves
the required nineteen in both cases.

Only the one-tag case needs enumeration. Its plane has a unique basis
$(e_i,P),(0,Q)$ after normalizing the first nonzero entry of $Q$ to
one and the corresponding entry of $P$ to zero. A change of basis
permutes the projective seeds and preserves nonjointness. This leaves
$20\cdot19^2(19^2+19+1)=2,750,820$ planes, including the infinity block.
At a finite seed the quadratic point $P+sQ$ must meet one of

* the full factor plane $W_i$ when it does not contain the entire line,
* an edge line in the active triangle, or
* a line through an active vertex parallel to a side of a different block.

Delete zero coefficients to see exhaustion. A singleton is covered by
one of its two incident edges whose direction differs from $Q$. In the
mixed case the two foreign coefficients must sum to zero. In either
line test, discard directions proportional to $Q$ because the resulting
support would be joint whenever the two lines meet. At infinity test
$Q\in W_j$ for any $j\ne i$, or $Q\in W_i$ and $P\notin W_i$.
A side explanation at infinity lies in two distinct factor planes.

The [plane census](../../../scripts/probes/probe_scalar_conic_planes.py)
intersects lines in the quotient by $Q$. The point control expands
each permitted line into its points, records the possible directions,
and compares the entire set of bad seeds for each plane. The maximum
at order 19 is **18** out of 20. Together with the other tag bounds and
the original lower witnesses this gives scalar error $19/20$ and
width-two error one. Thus 19 is the least admissible order from which
this construction works uniformly.

```sh
python3 -B scripts/probes/probe_scalar_conic_planes.py --primes 19 --point-control
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ScalarConicSharpTwentyThree \
  ArkLib.Research.ProximityGap.Frontier.ScalarConicBoundarySeventeen \
  ArkLib.Research.ProximityGap.Frontier.ScalarConicNonzeroGrid
```
