# The Reed–Solomon code of broken cubic-quartet pairs

The weighted edge discrepancies of the known cubic quartet form an **exact
Reed–Solomon code**, including after arbitrary nonuniform puncturing. At length
$n=16s$, quarter rate, this is an $[12s,10s,2s+1]$ code. This describes all
polynomial deformations of the old pair constraints, not only common matrix
transforms or deformations constant on quotient fibres.

Two consequences concern the second-prime quarter-rate search:

* At $n=2^{30}$, unless some nonzero constant scalar projection preserves every
  old pair, a deformation using at most two projective directions on its broken
  pairs must break at least **268,435,458** old pairs. With three directions the
  bound is **201,326,594**. The ordinary distance bound is 134,217,729.
* On the 64-site quotient, a saturated degree-13 quartet cannot preserve every
  old pair in **any** nonzero scalar projection. Consequently it must break at
  least **12** of the 48 old pairs, improving the degree/root bound of 11.
  The exclusion covers all primitive roots at the actual second prime,
  characteristic zero, and every splitting prime greater than $2^{512}$.

These are classification results, **not a prize solution or a new ceiling**.
The first failure at the second prime remains in the recorded interval
536,020,001–553,648,128. The budget is $2n$ at tolerance $2^{-128}$, dimension
$k=n/4$, and the second prime is
$P_2=2^{30}(2^{129}+13)+1$.

The exact deformation theorem and its production application below are written
mathematics. Lean checks the polynomial direction-capacity theorem and the two-
and three-direction deductions. The 64-site exclusion uses a complete finite
census, exact algebra, and a written norm bound. No new threshold is checked in
Lean. There are no conjectural inputs in these restricted results.

## Previous results and the new information

The [two-rank-drop construction](mca-two-rank-drops.md), section 5, recovers all
old equalities if at most $2s$ of the $12s$ equalities are omitted, and then proves
optimality of the resulting common-matrix family. The
[signed-face distance argument](quarter-saturated-label-distance.md) bounds the
number of preserved labels and identifies a fixed discrepancy direction at
minimum distance. The [septic scalar-projection census](quarter-septic-scalar-projection.md)
treats degree seven on 32 sites. The [quotient theorem](quartet-quotients.md)
also excludes a much larger class whose projective minor tuple descends to the
32-site quotient.

Here the new statements are **surjectivity onto the entire discrepancy code**,
its exact dimension after every puncture, sharp realizability of all minimal
supports, the direction-fibre restriction for the full production length, and
the degree-13 exclusion on 64 sites. The latter has a different row degree and
quotient from the earlier septic calculation. No small-field count is used as
a prediction for the named prime.

## Exact image of the face pairing

Let $K$ be any field containing an element $g$ of order $16s$, $s\ge1$, and put
$w=g^s$. Thus the characteristic does not divide $16s$. All assertions in this
section hold in characteristic zero and in every such finite characteristic,
including over extension fields. Let $H=\langle g\rangle$ and use $t=X^s$.
Define
\[
 \beta=w^2,\quad\alpha=w^{14},\quad
 R=t-\alpha,\quad S=t+\alpha,\quad C=t^2+\beta,\quad D=t^2-\alpha,
 \qquad A=RC-\beta SD,\quad M=\beta RD-SC.
\]
The four base heads are
\[
 (0,0),\quad(A,0),\quad(RC,SC),\quad(RC,\beta RD).
\]
Write their two scalar rows as $U,V$. The six edge factors, in the order
$01,02,03,12,13,23$, are $A,C,R,S,D,M$. Their root exponents modulo 16 are
\[
 (0,2,4),\ (5,13),\ (14),\ (6),\ (7,15),\ (8,10,12).
\]
Let $T\subset H$ be their $12s$ distinct roots after substitution. A site of
$T$ has exactly one prescribed pair $ij$. The other $4s$ sites are called old
holes, independently of any new received word.

The signed face row is
\[
 f_1=RCM,\quad f_2=-\beta ARD,\quad f_3=ASC,\quad
 f_0=-f_1-f_2-f_3=-\beta SDM.
\]
All four degrees are $6s$; $\sum f_i=0$ and $\sum f_iU_i=\sum f_iV_i=0$.
At the site of edge $ij$ its only nonzero coordinates are $f_i=-f_j$.
The factorization of $A,M$ and the disjoint exponent sets prove these assertions
in every allowed characteristic. They do not require transfer from a number
field. The probe separately verifies the polynomial identities in
$\mathbb Z[z]/(z^8+1)$.

**Exact image theorem.** For every integer $3s-1\le d\le6s-1$, the map
\[
 \Phi_d:(K[X]_{\le d})^4\longrightarrow K[X]_{\le d+6s},
 \qquad W\longmapsto\sum_{i=0}^3 f_iW_i
\]
is onto. Its kernel is precisely
\[
 W_i=T_0+aU_i+bV_i,\qquad
 \deg T_0\le d,\quad\deg a,\deg b\le d-3s,                 \tag{1}
\]
where a negative upper degree means the zero polynomial. Consequently its
kernel has dimension $3d-6s+3$.

**Proof.** Translate to $W_0=0$. If $\Phi_d(W)=0$, evaluation at the prescribed
edges gives all their scalar equalities. Thus $A\mid W_1$. Subtract $aU$ with
$a=W_1/A$; now $W_1=0$. The edges 02 and 12 imply $SC\mid W_2$. Subtract $bV$
with $b=W_2/(SC)$. The remaining $W_3$ vanishes at the $6s$ roots of $RDM$ and
has degree at most $d<6s$, so it is zero. The bounds on $a,b$ follow because
$A,SC$ have degree $3s$. Conversely (1) is in the kernel by the two syzygies.
The representation is unique after translation: its first entry determines
$a$ and its second determines $b$. Thus the translated kernel has dimension
$2(d-3s+1)$, including zero at $d=3s-1$. The translated source has dimension
$3(d+1)$; subtracting gives $d+6s+1$, exactly the target dimension. This proves
surjectivity. No inference about generic ranks is used.

At $x\in T$ on edge $ij$, orient it with $i<j$ and define the weighted error
\[
 e_x(W)=f_i(x)(W_i(x)-W_j(x))=\Phi_d(W)(x).                 \tag{2}
\]
Since $d+6s\le12s-1$, evaluation is injective on the target. Thus the image of
(2) is exactly the evaluation code of all polynomials of degree at most
$d+6s$ on $T$: an $[12s,d+6s+1,6s-d]$ Reed–Solomon code. Removing the weights
just gives an equivalent generalized Reed–Solomon code.

## Every nonuniform puncture, and sharpness

Fix **any** $E\subset T$ with $|E|=\ell$, without a union-of-fibres assumption.
Require that $W$ preserve every old pair outside $E$. Put
$L=\prod_{x\in T\setminus E}(X-x)$. The theorem gives the exact description
\[
 \Phi_d(W)=LQ,\qquad \deg Q\le h=d-6s+\ell.                \tag{3}
\]
If $h<0$, only $Q=0$ is allowed. Every indicated $Q$ occurs. Therefore the
space of scalar four-tuples satisfying these punctured constraints has dimension
\[
 3d-6s+3+\max(0,d-6s+\ell+1).                            \tag{4}
\]
In particular, at quarter rate $d=4s-1$, the dimension is
$6s+\max(0,\ell-2s)$, and $h=\ell-2s-1$.

This gives actual sharpness, not just a necessary root bound. At every chosen
set of $2s+1$ old sites, $Q=1$ yields a polynomial row breaking exactly those
pairs. For two coordinates take residuals $(1,c)$ to get one fixed direction.
At every chosen set of $2s+2$ sites, take residuals $(1,X)$; all changed pairs
then have different projective directions. Surjectivity supplies heads of the
required degree. These heads need not have the additional coincidences or
fresh labels needed for an MCA failure.

There is an efficient right inverse at quarter rate. Solve the **base**
$10\times12$ coefficient map once, giving degree-at-most-three translated
rows for the ten monomials of degree below ten. For a target polynomial $F$
of degree below $10s$, write uniquely
\[
 F(X)=\sum_{r=0}^{s-1}X^rF_r(X^s),\qquad\deg F_r<10.
\]
Apply the base inverse to each $F_r$ and reassemble. The resulting rows have
degree below $4s$. The program constructs these rows and checks their actual
edge differences, rather than testing only a dimension formula. For other
degrees it also checks the full coefficient map directly.

## Projective directions of the changed pairs

Now use two coordinate rows, and let $E$ be their **actual** union of broken
old pairs. Equation (3) supplies residuals $Q_0,Q_1$. At $x\in E$ on edge $ij$,
\[
 (W_i(x)-W_j(x))=\frac{L(x)}{f_i(x)}(Q_0(x),Q_1(x)).        \tag{5}
\]
The multiplier is nonzero and the residual pair never vanishes at a point of
$E$. This formula includes the projective direction at infinity.

There is a dichotomy.

1. If $Q_0,Q_1$ are linearly dependent over $K$, some nonzero **constant**
   scalar projection of the two rows preserves every old pair. This does not
   mean the new quartet is collinear.
2. Otherwise every projective direction occurs at at most $h$ sites of $E$.
   Indeed its inverse image consists of roots of a nonzero polynomial
   $aQ_0+bQ_1$ of degree at most $h$. This works over every extension of $K$.

Thus, if case 2 uses at most $r\ge2$ directions, quarter rate gives
\[
 \ell\le r(\ell-2s-1),\qquad
 \ell\ge\left\lceil\frac{r(2s+1)}{r-1}\right\rceil.        \tag{6}
\]
In particular two directions require $4s+2$ changes and three require $3s+2$.
At the first possible transverse support size $2s+2$, every direction occurs
only once. More generally, $r$ independent scalar residual rows require at
least $2s+r$ changed sites, directly from the dimension in (3).

For $s=2^{26}$, (6) is the production statement at the start. It allows arbitrary
received values, arbitrary distributions of changes within the physical
fibres, and arbitrary two-coordinate polynomial heads of degree below $k$. The exact
image theorem also applies coordinatewise at every positive interleaving width;
the two-direction statement applies whenever the selected coordinate residuals
are independent. This is not an unrestricted head-extraction theorem at any
width. If four such heads
improved the current ceiling while breaking at most $2s$ old equalities, they
would lie in (1), which the earlier optimality proof already excludes. With
more changes, (6) rules out concentrating all the new edge discrepancies in
two or three directions unless the displayed larger distance is paid. The
preserving-projection branch is explicitly retained.

Completing the **bad-label** line projectively does not evade (5) or (6):
a constant invertible change of the two rows permutes the projective directions.
Over P2 any set of at most $4n$ candidate directions can be made finite, since
$P_2+1>4n$. This removes an affine-chart artifact but creates no new core
incidences. In particular it does not undo the earlier incidence obstruction.

## A 64-site exclusion beyond the minimum-distance statement

Work on $\mu_{64}$, with the above cubic composed with $X^4$, and allow new rows
of degree at most **13**. Call a new quartet saturated if its four triangle
polynomials are nonzero and it has 52 distinct double sites on this grid.
The degree sum forces each triangle to have exactly its 26 simple double
roots, with no additional geometric root, and there are no common zeros of
all triangle polynomials, including at infinity.

**Projection exclusion.** Such a quartet cannot have a nonzero constant scalar
projection satisfying all 48 old pair equalities. This holds at P2 for every
primitive 64th root, over characteristic zero, and over any field of prime
characteristic $p>2^{512}$ containing $\mu_{64}$.

Suppose such a projected row existed. Translate its zeroth head to zero and
apply (1), with $s=4,d=13$. It is
\[
 (a+bX)U(X^4)+(c+dX)V(X^4).                               \tag{7}
\]
The two homogeneous linear multipliers have no common projective zero:
at such a zero all four projected head values coincide, making the entire
quartet collinear there and forcing all triangle minors to vanish. The same
argument rules out an identically zero translated projection. Hence their
ratio is an invertible Möbius map.

At an old hole, a new pair can coincide in (7) only if this map takes one of
the six targets given by nonzero base pair differences. Among 52 new double
sites at least four must be old holes, since there are only 48 old pair sites.
It suffices to exclude a Möbius map hitting the allowed target sets on four
of the sixteen old holes.

The exact enumeration gives:

| Field | Assignments on three holes with distinct targets | Distinct maps | Maps hitting at least four holes |
|---|---:|---:|---:|
| 65537, control | 85,120 | 84,928 | 64, each hitting precisely four holes and no other new pair |
| P2, each of its 32 primitive roots | 85,120 | 85,120 | **0** |
| $553\cdot2^{768}+1$ | 85,120 | 85,120 | **0** |

All three-hole subsets and all their distinct target triples are enumerated.
Three distinct inputs and targets determine a unique invertible projectivity.
A map with four hits must occur in this enumeration. This is exhaustive over
arbitrary field extensions too, because those three constraints determine a
map over the base field. A fixed shear makes the finite target sets avoid
infinity; it discards no projectivity and imposes no restriction on its poles.
The control field's extra maps are explicitly retained rather than treated
as characteristic-zero evidence.

**Symbolic large-characteristic validity.** Work in $\mathbb Z[\zeta_{64}]$.
A pair-projection constraint on (7) has coefficient row
\[
 (\Delta U, X\Delta U, \Delta V, X\Delta V).
\]
At every complex embedding, each coordinate of every base pair difference
has absolute value at most eight: $|R|,|S|,|C|,|D|\le2$ and
$|\beta|=1$. Thus the Euclidean norm of each coefficient row is at most 16.
Every square minor of order at most four has each conjugate bounded by
$16^4$. Its absolute norm is at most $(16^4)^{32}=2^{512}$. A nonzero minor
cannot vanish modulo any larger prime. Zero minors remain zero. This applies
to every selected pair and every triple or fourth-point comparison, including
the rank and target-distinctness conditions. All primitive roots in
characteristic zero are conjugate, so the assertion transports to every
primitive root in every characteristic above the bound.

The large modulus is prime by Proth's criterion: 553 is odd and below
$2^{768}$, and the verifier checks
$3^{(p-1)/2}\equiv-1\pmod p$. It exceeds the norm bound. P2 is smaller, so the
separate exact checks at **all 32 primitive roots** are essential; no transfer
claim at P2 is inferred from this bound.

Finally, the exact image theorem says that a nontrivial degree-13 deformation
must change at least $6s-d=11$ old sites. At exactly 11 changes, both residuals
in (3) are constants, yielding the forbidden preserving projection. Therefore
saturation requires at least **12 changes**, and at the twelve-change boundary
the two residuals must be independent linear polynomials. Their discrepancy
directions at the twelve changed sites are all distinct. This does not prove
that such a quartet exists.

A saturated degree-13 seed on 64 sites is relevant to a possible improved
production construction: its raw repeated-site benefit is $52-3\cdot13=13$,
above the cubic's $12-3\cdot3=3$ after the corresponding rescaling
($13/64>3/16$). It would still require balanced core allocation, varying fresh
labels after lifting, and an actual label count. The present result excludes
its closest punctured deformations; it supplies none of those missing data.

## Reproduction and remaining gap

```sh
python3 -B scripts/probes/probe_pp26_puncture.py --all-second-roots
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizePuncture.lean
```

The full probe verifies integral identities, all 4,096 base punctures at each
of four fields, constructive nonuniform completions at lengths 16, 32 and 64,
and the variable-degree pairing ranks 36, 38, 40, 48 at degrees 11, 13, 15, 23
on 64 sites. Its projection census and Proth certificate use exact integers.
`--skip-projection` runs only the algebra and reconstruction regressions;
without `--all-second-roots` only the first chosen P2 root is checked.

Lean's `direction_fiber_bound` and `polynomial_direction_capacity` prove the
homogeneous root count and finite cover bound, including directions at infinity.
The two- and three-direction corollaries and production arithmetic also pass.
Every printed axiom set is contained in `propext`, `Classical.choice`,
`Quot.sound`. The exact image and surjectivity proof, its geometric use, and
the finite census remain outside the kernel.

The first construction attempt, using arbitrarily placed minimum punctures,
produces genuine low-degree heads but forces a single discrepancy direction;
there is no justified improvement in core incidence or bad-label count.
The independent Möbius completion method excludes the entire preserving-
projection branch for saturated degree-13 seeds on 64 sites. At production
length that branch is still open, as are deformations with many distinct
transverse directions, nonsaturated richer incidence patterns, and witnesses
using more than four heads. The unchanged first-failure interval above is the
remaining operational gap.
