# Erasures and affine relations between punctured centers

Take the first prime, $n=4h=2^{30}$, $k=2h$, $e=h+1$ and bad-label
budget $n$. A [punctured quartet](first-prime-punctured-four-list.md)
means four distinct polynomials $P_i$ of degree at most $D=2h-2$ within
$e$ errors of a center $Y$ on a grid of $n$ sites with one site $z$
removed. This is exactly the configuration whose existence would break
the half-rate MCA successor on the named subgroup. The following are
necessary conditions and an algorithm. Existence on that subgroup stays
open.

* On any injective grid the distance to **every fifth polynomial** is
  at least **357,913,941**. The same argument gives a rational-function
  bound. The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedPairErasure.lean)
  includes both bounds and the resulting uniqueness with erasures.
* On the named subgroup a center and each of its rotations of order
  at least four differ on **at least 89,478,483** common sites even
  after arbitrary nonzero rescaling and addition of any degree-$D$
  polynomial. There is a simultaneous version for reflections and
  low-degree rational multipliers below. This tests the **values of
  the center**. The [private-color bounds](half-quartet-exceptional-ratios.md)
  concern the partition into error sets.
* Given a received pair at any positive finite width $w$, one can
  **decide whether an over-budget completion exists** with up to
  **89,478,483 whole positions erased**, without being told the puncture.
  The written algorithm [P] takes $O(wn\log^2 n)$ field operations with
  fast polynomial arithmetic on the production field. A [small
  implementation](../../../scripts/probes/shifted-pair-erasure.py) [C]
  tests the interpolation engine, including a new 32-site example
  outside the subgroup setting. A run at full production length would
  still be expensive.

## 1. The cost of a fifth word

Write $E_i$ for the errors of $P_i$ against $Y$. On the $4h-1$ sites
each pair of error sets has union of size at least $2h+1$ by the
polynomial root bound. Each intersection has size at most one.
Consequently on any subset $M$ at least $3|M|-6$ of the fourfold
incidences are correct. To see this, count at most one error per site
initially. Each further error can be charged to a distinct pair of
errors there. Each pair is available at most once.

Let $\deg f\le D+d$ and $\deg b\le d$. Let $M$ consist of the sites where
$f(x)=b(x)Y(x)$, allowing simultaneous zeros. If $f$ differs from
every polynomial $bP_i$, then
$$
    3|M|-6 \le \sum_{i=0}^3 \deg(f-bP_i) \le 4(D+d),
    \qquad 3|M|+2\le 8h+4d.
$$
Indeed each correct incidence at a counted site supplies a root of the
corresponding nonzero difference. For $b=1$ and $d=0$ the limit is
715,827,882 agreements. A quartet member has $3h-2=805,306,366$.
Thus even if two candidate punctures differ, any degree-$D$ polynomial
close to another center agreeing with the first on all but $t$ of its
own unpunctured sites must be an original member if $3t+4<h$.
The precise retained-set formulation is theorem `recover` in Lean.
Only the polynomial gap and uniqueness statements here are formalized.

## 2. A restriction on the production subgroup

Take $H=\mu_n$. For a rotation $g(x)=\tau x$ put $Y_g(x)=Y(gx)$,
and for a reflection $g(x)=\tau/x$ put $Y_g(x)=x^D Y(gx)$, with
$\tau\in H$. For polynomials $A,B,C$ with $A,B$ nonzero, let
$\deg A,\deg B\le d$, $\deg C\le D+d$.
On the common domain $x\ne z,\ gx\ne z$ write $t$ for the number
of failures of
$$
                     B(x)Y_g(x)=A(x)Y(x)+C(x).
$$

**There is a subgroup of the dihedral group of size at most four,
depending only on the quartet, outside which every such relation has**
$$
                           3t+4d\ge h-7.
$$
In particular every rotation except the identity and the half-turn
obeys this inequality. An exact relation requires $d\ge67,108,863$
outside the exceptional subgroup, even with the allowance for $C$.

To prove it, transform $P_i$ by the same rule as $Y$ to obtain
polynomials $Q_i$ of degree at most $D$ in a quartet for $Y_g$.
If $3t+4d<h-7$, then for every $i$ the polynomial $AP_i+C$
agrees with $B Y_g$ on at least $3h-3-t$ sites, allowing one further
loss for the transformed hole. Section 1 gives a polynomial identity
$$
                 AP_i+C=B Q_{\pi(i)} .
$$
The indices form a permutation since $A$ is nonzero.

To locate an invariant set even where $A$ or $B$ vanishes, use the
six pair differences at each site. Subtract the minimum of their
vanishing orders from all six orders at that site. Record which residual orders
are positive. The polynomial identities preserve this pattern up to
the single permutation $\pi$, since subtracting the minimum removes
the common shift. A rotation or reflection is unramified on $H$ and
the reflection's factor $x^D$ is a unit there.

The [three profiles](first-prime-punctured-four-list.md#the-three-possible-error-patterns)
give small invariant sets using only these residual orders.
Whenever $E_i,E_j$ meet, the difference $P_i-P_j$ has precisely
$D$ distinct, simple roots, all the sites where both are correct.
At a double error the two incorrect values therefore differ. At a
triple error all four values are distinct. At an all-correct site
in the complete profile every difference has simple order one, so
the residual orders there are all zero.

| Profile | Invariant set | Size |
|---|---|---:|
| Six distinct overlaps | All six residual orders zero, at the puncture and all-correct site | 2 |
| Triple overlap | All six residual orders zero, at the puncture and triple site | 2 |
| One missing edge | At most one residual order positive, at the puncture and five doubles | 6 |

At a private site exactly three differences vanish. In the last row
only the missing-edge pair can agree at the puncture, so both of
its possibilities are included. Every rotation preserving the
indicated set has order dividing its cardinality by freeness of
the action. The rotation group is a 2-group, giving a stabilizer
of at most two rotations. Products of two reflections are rotations,
so the full stabilizer has size at most four. Taking this stabilizer
as the exceptional subgroup proves the claim.

This also gives a direct test on a partial scalar center. If the
displayed relation holds on retained common sites, add the number
of untested common sites to the mismatch count. A value below the
bound rules out the quartet for rotations of order at least four.
There is no need to guess its marking.

## 3. Find the quartet with erasures

Suppose at most $t$ ordinary positions are unavailable with $3t+4<h$.
Seek a nonzero polynomial $Q(X,Z)$ of $Z$-degree at most four and
weighted degree at most $4D+6=8h-2$ with weights $(1,D)$. Require
multiplicity at least three at every observed $(x,Y(x))$.
It suffices to solve this one homogeneous problem.

If a completion exists, such a polynomial is supplied by
$$
   \prod_x(X-x)^{\max(0,r_x-1)}\prod_{i=0}^3(Z-P_i(X)),
   \qquad r_x=\#\{i:x\in E_i\},
$$
with the first product on observed sites. Its first factor has degree
at most six by the incidence argument. This uses the promised structure
instead of a dimension count. Conversely every solution must vanish
identically on the graph of each $P_i$, since substituting $P_i$
gives at least $3(3h-2-t)>8h-2$ roots with multiplicities. Thus its
monic normalization in $Z$ is the unique product of the four linear
factors. Reject if no such solution exists or the normalization
does not have polynomial coefficients and degree four.

Extract factors using the [simple-root procedure](shifted-pair-extraction.md#recover-all-four-without-a-field-search).
Each remaining head has an observed private site because at least
$h-2$ sites are private to it. With $j$ factors left, a specialization
$(Z-Y(x))^{j-1}(Z-u)$ with $u\ne Y(x)$ identifies a simple branch.
Read $u$ from the next-to-leading coefficient. Lift it through degree
$D$ in $X-x$ and verify the factor exactly before dividing it out.
Require four distinct polynomials of degree at most $D$.

### Determine the erased values and possible punctures

Evaluate the four recovered heads on the full grid. Where at least
two values are equal the repeated value is the only possible center
on an ordinary site. A double error cannot give two equal incorrect
values, by the saturated pair argument of section 2. At a triple site
the correct head is unique once the errors elsewhere are counted,
because every head must have exactly $h+1$ errors.

If the hole is unknown it can only be a site with at most one
equal pair. There are at most seven such sites in a valid completion,
including the six doubles and puncture in the complete profile.
If the number exceeds seven, reject. For each possibility compatible
with observations, fill repeated values and try each of four choices
at the one possible all-distinct ordinary site. Reject candidates
with more than one such ordinary site. Check every retained value
and all four error counts. These checks also handle spurious
interpolation solutions. The bound is constant in $n$.

## 4. Apply the test to partially observed pairs

Use the [six-column extraction](shifted-pair-extraction.md) at the
named parameters, with all components available at each retained
position. An over-budget pair necessarily has, up to codeword
translations and a constant invertible mixing, ordinary rows
$c_j(XW,W)$ where $W$ is nonzero at $h+1$ sites, $c$ is a nonzero
vector, and some row is off this line at the hole.

1. On the retained sites seek a common relation of degree at most one
   modulo $C_{k+1}$. If none exists, seek the quadratic one modulo
   $C_{k+2}$. Here $C_r$ denotes evaluations of degree below $r$.
   In the normalized basis any quadratic relation $(P,Q)$ has zero
   codeword remainder after subtracting the translations, from the
   $3h-2-t\ge k+2$ remaining ordinary zeros. Then $XP+Q=0$ by the
   $h+1-t\ge4$ remaining nonzero sites. The relation is generated
   by $(1,-X)$ if the hole was erased. If it was observed, $P$ must
   also vanish there. Thus the *first* successful degree has a unique
   relation up to scalar. In the original basis it recovers the
   independent affine direction $(S,T)$, and in the second case the
   common linear factor recovers the observed hole. Reject failures
   of these tests. In the first case require the hole to be erased.
2. Use the recovered constant basis to write the rows as $(U_j,V_j)$.
   On observed ordinary sites interpolate $U_j-XV_j$ as a polynomial
   of degree at most $k$ and subtract a pair of degree below $k$ with
   that difference. Check the degrees and the off-line condition
   at an observed hole. Write the remaining ordinary rows as
   $(X Y_j,Y_j)$. Require rank one for the $Y_j$ modulo the punctured
   $C_{k-1}$ restricted to the retained ordinary sites. The rank
   cannot drop under these erasures since $W$ is nonzero and has
   at least $k-1$ retained zeros. Choose a nonzero class with
   representative $Y$ and compute $Y_j=b_jY+R_j$ with $\deg R_j\le D$.
   Under a valid completion this same representation holds on
   every ordinary position. Uniqueness follows because each code
   remainder is determined on the retained sites. The scalar center
   is an affine rescaling of the original one by a nonzero constant
   and a degree-$D$ polynomial.
3. Apply section 3, respecting whether the hole is known or erased.
   Recover the vector heads using $b_jP_i+R_j$ and undo the
   translations and mixing. If the hole was observed, count distinct
   finite fresh labels in the **original** coordinates as in
   [the full-pair test](shifted-pair-extraction.md#count-in-the-original-scalar-coordinate).
   Accept if a candidate exceeds $n$. Any true over-budget completion
   occurs among these candidates and passes the count by the full-pair
   theorem.
4. If the hole was erased, a valid scalar candidate always admits an
   over-budget choice there. In normalized coordinates after removing
   the translations from $R_j$, give the hole the two row vectors
   $b u,b v$. For the distinct head values $q=P_i(z)$ the extra
   labels solve $(u-zq)+\lambda(v-q)=0$. Choose $v$ different from all
   $q$ and $u\ne zv$. These labels are distinct. Avoid all ordinary
   labels and the one projective label sent to infinity by the mixing.
   This forbids at most $4(n+1)+1$ choices of $u$ in the much larger
   field. The ordinary sites contribute at least $n-2-m_0$ finite
   labels after mixing, where $m_0$ counts the all-correct sites.
   There are four distinct hole values for $m_0=1$ and at least three
   otherwise. This always gives more than $n$ bad labels. Each is
   certified by a joint core and a fresh match.

## 5. Why the algorithm can be quasi-linear

The interpolation is the only large structured linear system.
Represent the five coefficients in $Z$ as one polynomial row,
starting from the five standard basis rows. Order leading terms by
weighted degree, breaking ties by larger column index. Maintain a
basis whose five leading positions are distinct and equal the row
indices. This implies that a polynomial combination has degree given
by the largest shifted leading term in that combination, since the
largest terms in different rows cannot cancel each other.

At a site $(x,y)$ impose the coefficients of $U^r V^j$ in
$Q(x+U,y+V)$ for $r+j<3$, in increasing $j$, then increasing $r$.
On the current module each next constraint transforms under
multiplication by $a(X)$ by the scalar $a(x)$, since the lower
$r$ constraints already vanish. Among rows with nonzero discrepancy
use the smallest leading term as pivot. Subtract constant multiples
from the other rows and multiply the pivot by $X-x$. The leading
positions are preserved. The new rows span exactly the new module
because after clearing the other discrepancies the pivot coefficient
must vanish at $x$. Each constraint is independent. Products of
previous-site cubic vanishers times $(X-x)^r(Z-y)^j$ witness this.
A smallest final row solves the bounded problem if any row can.

To batch, store the product tree of $(X-x)^3$. For a block compute
the row transformation matrix $L$ on its left half recursively.
Pass the transformed rows, reduced modulo the right product, to the
right half and compute its transformation $R$. Return $RL$. The
incoming rows needed at each node can be reduced modulo its product,
because the jets are unchanged. Keep their true shifted degrees
separately, increasing only the pivot by one per update.
The transformation entries have degree at most six times the number
of sites in that block. With polynomial multiplication cost $M(n)$,
all levels together cost $O(M(n)\log n)$ field operations, using
reversed series division by Newton iteration for the remainders.

The other steps use constant-column elimination, multipoint evaluation
and interpolation, power-series Newton lifting for the simple roots,
and sorting labels. For example, to form each quotient matrix,
interpolate each shifted column on the retained sites and take its
coefficient tail. Interpolation uses a vanisher product tree, evaluating
its derivative at the leaves and combining the weighted partial fractions
back up the tree. For a simple branch, doubling the precision in powers
of $X-x$ by Newton's formula uses polynomial arithmetic at that precision,
followed by one Taylor shift back. The shift is a convolution after
factorial scaling since $p>D$. Labels can be sorted in $O(n\log n)$
comparisons. In the first field $2^{36}$ divides $p-1$, enough for
radix-two transforms for these products (or split into a constant
number of blocks). Thus $M(n)=O(n\log n)$ for the required lengths.
The algorithm uses no enumeration of the field or of markings.

## 6. Exact small controls

The [32-site subgroup census](paley-four-fiber-descent.md#5-exhaustive-censuses)
excludes several fields for that small subgroup. For a positive
control use a different injective grid over $\mathbf F_{43}$.
Set
$$
  V(t)=(t+1)(t-2)(t-4),\qquad
  A=V(X^3),\qquad
  B=X\bigl(V(1)+(X^3-1)(40X^3+22)\bigr).
$$
The four locators $A+u(X+u)B$ for $u=0,1,6,36$ have nine simple
roots each and union size 30. The last three are related by the
order-three rotation $X\mapsto6X$. Add the all-correct site 0 and
the hole 5. Write $S$ for the vanisher of the 31 ordinary sites.
The center is zero off the first error set and $-(S/A)(x)/B(x)$
on it. The probe interpolates the heads from each agreement set and
checks their degrees and mismatches. Use $(xY(x),Y(x))$ on ordinary
sites and $(0,32)$ at the hole. The four hole values of the heads
are $0,13,27,7$. The resulting pair has at least **34** distinct bad
labels by direct joint-core and fresh-site checks. It uses a grid
which is not a subgroup.

Run `python3 -B scripts/probes/shifted-pair-erasure.py`. With zero
erasures or any single erased site, the interpolation recovers the
original quartet in all 33 cases. Six cases have minimum weighted
degree 61 and the other 27 have degree 62. On $\mu_{32}$ over the
first named prime a separate input $Y(g^i)=i^5+7i+11$, $1\le i<32$,
gives minimum degrees 65, 64 and 64 with no erasure, exponent 2
erased and exponent 17 erased, respectively. Independent dense
elimination checks each degree and the preceding degree. These are
rejections of the supplied centers only.

The probe implements recursive matrix interpolation with schoolbook
polynomial operations and one-digit lifting, on small scalar examples.
It does not implement fast production arithmetic or the complete
arbitrary-width search.
