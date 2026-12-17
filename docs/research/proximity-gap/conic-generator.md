# A sharp large-seed loss over a scalar alphabet

For a field $F$ of odd order $q\ge 37$ and characteristic at least five,
there is an ordinary scalar linear code $C\le F^{3(q+1)}$ at radius
three errors and a uniform two-input generator $G$ with exactly $q+1$
seeds such that

$$
\varepsilon_G(C)=\frac{q}{q+1},\qquad
\varepsilon_G(C^{\bowtie 2})=1.
$$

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
