# Four scalar polynomials and one exceptional fold at quarter rate

Take the order-$n=2^{30}$ subgroup $H$ of the first designated prime field. Put
$d=n/4-1=268435455$, $D=d-1$, $t=n-e$, $T=t-1$ and
$447392428\le e\le480946858$. The budget is $n$ distinct bad labels.
The [quartic classification](quarter-collinear-interval.md) and
[three-head reconstruction](quarter-three-head-root-score.md) give the
starting point. The classification uses a written surface argument.

**Decision theorem.** An unrestricted overrun exists exactly when at least
one of the following tests succeeds. They use no optimization over received
rows or sets of scalar labels.

1. **Three polynomials.** The maximum three-fiber score $S$ in the
   reconstruction theorem exceeds $6T-2n-3D$.
2. **Four polynomials.** Four distinct scalar polynomials of degree at most
   $D$ admit the allocation below with capacity at least $n+1$. Each
   assigned label will need just one agreement outside its head's core.
3. **One extra fold.** A tight triple of degree at most $D$ and a single
   fraction $N/B$, with $\deg N\le d$ and $0\ne B$ of degree at most one,
   pass the test below. This case is needed only when $S=6T-2n-3D$ and
   $e\ge474924269$.

In particular, **through 474,924,268 errors, tests 1 and 2 suffice**. This
extends the [previous four-head decision range](quarter-mca-four-collinear.md)
by 1,966,560 counts and removes the need to allow several fresh agreements
in that range. For the first failures $E,E_4,E_3$ of unrestricted,
four-collinear-head and three-head MCA, respectively,
$$
 E<E_4\quad\Longrightarrow\quad
 E\ge474924269,\qquad E+1=E_4=E_3,\qquad S\equiv4\pmod6 .
$$
The earlier alternative $S\equiv3$ is excluded. These are reductions.
The exact first failure is still unknown. Test 1 alone already entails a
large unresolved arithmetic problem on $H$.

## Why the fourth word matters

Counting pairs of agreement sets treats an extra fold as a fourth word
with a somewhat worse distance bound. That loses the relation among the
six differences. Instead form the three products of opposite differences.
They satisfy one linear relation even when the fourth word is rational.
Two matches mark a root of a product. Three matches remove one degree
from every product, and four remove two. This prices multiple matches
using the **same** three-fiber score as the independent attack in test 1.

There is a limit to the argument. The new pencil may have degree bigger
than $D$. In fact it must do so if test 1 fails. That leaves too little
room for triple coincidences. An extra word must then match on so many
singly owned sites that it is unique as a rational function. This use of
the degree cutoff also gives a way to recover the function. The earlier
[cross-ratio bounds](quarter-four-head-cross-ratio-barrier.md) deal with
four polynomial heads. The fourth word here may be just one folded
witness with a pole.

## Allocation and reconstruction for four polynomials

At each site partition the four indices by equality of their scalar
values. Choose one entire block to own the site, or leave it a hole.
A core is the set of sites owned by its index. Require every core to
have size at least $T$. For $q$ blocks the site's capacity is

| Choice | Capacity |
| --- | ---: |
| Hole | $q$ |
| Owned, $q>1$ | 1 |
| Owned, $q=1$ | 0 |

Add over the grid. For sufficiency use row pairs $(Xf_i,f_i)$ and receive
the owning pair at every covered site. At a covered site $x$ with a
different block assign $-x$ to a foreign head. At a hole choose a received
pair $(U,W)$ off the common line. The $q$ values
$-(U-xf_i(x))/(W-f_i(x))$ for the different blocks are distinct, finite
and can avoid all previously used labels. Indeed choose $W$ avoiding the
block values, then exclude $xW$ and at most $q$ first coordinates per
forbidden label. Reserve the ordinary labels first. The field has more
than $16n+5$ elements. Each label has $T>d$ core sites and one fresh
agreement. Any joint explanation there would have to be its head on both
rows, impossible at the fresh site. The same argument works with three
polynomials.

For necessity start with actual collinear heads. Subtract the first row
pair from the received pair and the corresponding fold from each witness.
The remaining heads are $f_i(P,Q)$ where $(P,Q)$ is primitive, of maximum
degree $a\ge1$ by the quartic classification. Thus $\deg f_i\le d-a$.
The two direction polynomials never vanish together, so the scalar
partition is the vector partition. A covered site can give a fresh
agreement only by annihilating the common direction. At most one
assigned label can use it. At a hole there is at most one label per
block. The table therefore bounds total fresh incidences from above.

Suppose all four populations $L_i$ are at least three. Write $c_i$ for
core sizes and $u_i=(T-c_i)_+$. Each label needs at least $1+u_i$ fresh
sites. A family with $n+1$ labels consequently has capacity at least
$n+1+3\sum u_i$. With $h$ holes the capacity is at most $n+3h$, so
there are enough holes to fill every deficit. Make a deficient head an
owner at a hole. This costs at most three units, including when all
values coincide. Repeating yields test 2. In particular this treats the
four-rich-head case.

## One calculation for both kinds of fourth word

Suppose test 1 fails. Select $n+1$ distinct bad labels with witnesses.
The quartic classification either gives four rich collinear heads or
three rich collinear heads and at most 2047 other labels. In the latter
case absorb any witness equal to a primary fold into that head. Let $b$
be the remaining count and $L=n+1-b$. We can assume $b\ge1$.

Let $x,r$ count primary pair-only and triple coincidences, irrespective
of the received rows. Let $h,z,y,c$ count sites owned by zero, one, two
and three primary heads. Put $C=\sum c_i=z+2y+3c$ and
$V=3n-6T+2x+3r$. The [three-head site count](quarter-successor-split-pencil.md#seven-units-of-slack)
and the root-score bound give
$$
 L+\sum_i(L_i-2)u_i\le V\le n-3(a-1).
$$
For the second inequality divide the two nonzero differences from the
first head by their gcd. The resulting degree is at most $d-a-r$ and
there are at least $x$ target sites. Each population is at least
$n-2046-2(e+1)>2048$, so all $u_i=0$ and $C\ge3T$.

For an extra scalar $\lambda$ let $N$ be its translated witness and
$B=P+\lambda Q$. Nonconstant direction ensures $B\ne0$. Use the three
primary core sets and the fourth word's agreement set. If instead
starting from test 2, use its four cores and set $N=f_4,B=1$.
With $v_j$ sites in exactly $j$ of the four sets, let
$A=\sum jv_j$, $I=\sum\binom j2 v_j$. For cyclic $(i,j,k)$ the three
nonzero products
$$
            (f_i-f_j)(N-Bf_k)
$$
sum to zero. The raw degree bound $M$, total hits and pair bound satisfy

| Fourth word | $M$ | $A$ | $I$ |
| --- | ---: | ---: | ---: |
| Folded witness | $2d-a$ | $\ge4T+1$ | $\le3(d-a)+3d=3M$ |
| Fourth core | $2D$ | $\ge4T$ | $\le6D=3M$ |

For a fold, a hit on any owned site with received scalar coordinate $F$
means $N=BF$ there. This includes simultaneous zeros of $N,B$. Each
pair intersection is bounded by the degree of its nonzero difference.

At a site counted by $v_3$ each product has a vanishing factor. At a
site counted by $v_4$ both factors vanish. Remove this common divisor of
degree $J=v_3+2v_4$. The $v_2$ sites are disjoint from it and each
marks a zero of a product. Divide by the remaining common gcd. With two
appropriately signed products as endpoints, let $m$ be the reduced
degree and $R$ the number of target sites. Each extra degree removed
loses at most one mark, so
$$
              m+J\le M,\qquad v_2+m+J\le R+M .
$$
The elementary identity
$$
 2v_2+3J+I+3n=3A+3v_0+3v_4
$$
now gives
$$
 2R-3m\ge 2v_2+3J-3M\ge3A-3n-6M
 \ge 6T-2n-3D+67108877.
$$
This beats the allowed score for degree at most $D$. Consequently
$$
 d\le m\le M-J\le 2D+2n-4T,\qquad 2R-3m\ge671088657 . \tag{1}
$$
The upper bound uses $J\ge A-2n$. In particular a constant cross ratio
cannot give any earlier failure than the three-head test. A fourth-core
allocation with capacity above $n$ has at least one hole, so in that
case $J\ge A-2n+2$ and the upper bound decreases by two. Moreover
$R-2m\ge v_2+2J-4D=A-n+v_0+v_4-4D\ge223696221$ for such
an allocation. Each of the three fibers has at least this many sites.

## Uniqueness of the extra rational function

For a fold write $u,v,w$ for the numbers of hits on primary singles,
doubles and triples. We have $J=c+v+w$. By (1)
$$
          c+v+w\le d-a,\qquad u\ge t-h-d+a+c .                 \tag{2}
$$
Two such folds therefore share at least $2(t-h-d+a+c)-z$ hit singles.
Since $z+2h+3T\le 2n+c$, this exceeds $d+a$ by at least
$5t-3-2n-3d+a+c\ge11184815$. Their determinant $N_1B_2-N_2B_1$ vanishes
identically. Thus all extra labels give **one rational function**.
When $b\ge2$, the reduced denominator divides two coprime linear
combinations of $P,Q$. It is constant. Solving the two scalar equations
for the row pair gives a fourth scalar polynomial $f_4$ with
$\deg f_4\le d-a$. When $b\ge3$ the hole-filling argument already
proves test 2.

## Saturation when one or two labels remain

Let $1\le b\le2$. Then $a=1$ and $\delta=n-V$ satisfies $0\le\delta\le b-1$.
The primary fresh-incidence bound $L\le n+2h-c$ and
$C=n-h+y+2c$ give
$$
 \delta+2(x-y)+3(r-c)+2(C-3T)\le b-1 .
$$
All terms are nonnegative. Thus every primary has exactly $T$ core
sites, $x=y$, $r=c$, $2h=r-\delta$, $z=2n-3T+\delta$. In particular
every coincident pair and every triple is owned by all its coinciding
indices. Every hole has three different primary values. All holes
are off the direction line, since an on-line hole would cost two of
the $n+2h-c$ slots while at most one can be lost.

For $b=2$ let $U,V_2,W$ denote the numbers of owned singles, doubles and
triples where $f_4$ equals the received scalar coordinate. Put
$\ell=T-U-V_2-W$. The three degree bounds give
$$
 U+2V_2+3W\le3D,\qquad
 W\le 2\ell-(5T-2n-3D)+\delta\le2\ell-11184814 ,
$$
using $U\le z$. Hence $\ell\ge5592407$. Each label needs $\ell+1$
fresh hits. At most one per label can be on covered sites, by the
linear direction. The same hole cannot work for both since it is
off the line. Thus $2\ell\le h$. At a hole used by a fourth label
where $f_4=f_i$, that label takes the unique possible fresh slot
for primary $i$. At most $1-\delta$ such slots can be lost. At least
$2\ell-1+\delta$ holes therefore have all four values different.

Promote $\ell$ of these holes to the fourth core. All four cores now
have size $T$, and exactly $W$ covered sites have four owners. If $g$
of the original holes had four different values, the capacity is
$$
 n+2(h-\ell)-W+(g-\ell)\ge n+16777221 .
$$
Indeed $2(h-\ell)\ge2\ell$ and $g-\ell\ge\ell-1+\delta$.
This proves test 2 even for two labels needing many fresh sites.

## A tight triple and a single extra fold

For test 3 take three distinct polynomials $f_i$ of degree at most $D$.
Assign each pair-only site to its agreeing pair and every triple site
to all three. At each all-distinct site choose one owner or a hole.
Require all three core sizes to be $T$ and $2h=r$. Call a covered
nontriple site ordinary. At covered sites write $F$ for the owner's
value. A fraction in test 3 must satisfy the following conditions.

* $B$ has no zero at an ordinary site.
* Count each covered site where $N=BF$. Count each hole where $N\ne Bf_i$
  for **all** three indices. There must be at least $t$ counted sites.

In these tests $N,B$ need not be coprime. For $b=1$, saturation gives
exactly this allocation and $S=6T-2n-3D$. The $n$ primary labels use
every possible slot, each exactly once. A zero of $B$ at an ordinary
site would reserve its only slot for the outsider. At a hole where
$N=Bf_i$, an outsider hit would take a required slot from primary $i$.
This proves necessity. In particular the upper bound on $S$ differs
from strict failure only by equality. Relaxing the error count by
one raises the three-head capacity by six.

Conversely, set the outsider scalar to zero. Use $(B,Q)$ as direction,
taking $Q=1$ for nonconstant $B$ and $Q=X$ otherwise. At each covered
site receive $F(B,Q)$. On ordinary sites assign $-B/Q$ to a foreign
primary head. These labels are finite, nonzero and distinct. At each
counted hole choose the first received coordinate $U=N$. At other
holes choose $U$ outside the three $Bf_i$ values. Choose the second
coordinate $Y$ to avoid the $Qf_i$, the line $BY=QU$ and any collision
of $-(U-Bf_i)/(Y-Qf_i)$ with earlier labels. When $B=0$ we have
$U\ne0$, so the line condition holds automatically. Each previous
nonzero label excludes at most one choice per head, and the field is
larger than $3n+4$. This constructs all $n$ primary labels with
nonjoint supports.

The polynomial $N$ cannot equal any $Bf_i$ identically. It would have
no counted holes, and on covered sites it could match only in the
corresponding core or at a zero of $B$, which on the covered set
can occur only on a triple. Let $M_c$ count covered hits. Then
$2M_c-z\le3d$ by the three difference degrees. Thus at least
$5592407$ of any $t$ counted sites are holes. A joint explanation on
those $t$ sites would have polynomial rows $(N,G)$, by uniqueness of
the first row. It would force $BG=NQ$ at $t-h>d+1$ or more covered
sites, hence identically. This is impossible on any counted hole,
which is off the line. Thus the outsider too has a nonjoint support.
The construction proves sufficiency whether or not the fraction extends
to a polynomial head.

### The cutoff

Under failure of test 1, (2) gives $u\ge t-h-d+1+r$. Conversely
$u\le z$ and $2(t-h)-z\le3d$ give
$$
        5t-2n-3d-3\le r\le4n+2d-8t+4.
$$
Consequently $13t\le6n+5d+7$, or $e\ge474924269$. Substituting the
lower bound for $r$ into $m\le2d-1-r-(t-h-z)$ gives $m\le307582289$.
The marked sites in (1) now number $y-v+u$ and $J=r+v+w$. Hence
$$
 2R-3m\ge S+2u+v+3w-3d\ge S+2t-4d+1\ge715827893 ,
$$
by $v+w\le d-1-r$. The reduced cross ratio is above the degree cutoff
for test 1. Using it directly as a three-head attack would be invalid.
If $E<E_4$, neither test 1 nor test 2 can work at $E$, so $b=1$.
The tight score gives the claimed residue and next-error result.

### Recovering the fraction for fixed primary data

For fixed primary polynomials and owners with test 1 excluded, let
$u_0=t-h-d+1+r$ and $s=z-u_0$. Reject if $s<0$. Otherwise solve
one homogeneous system on the singles
$$
           P_*=Q_* F,\qquad \deg P_*\le d+s,\quad \deg Q_*\le1+s .
$$
A qualifying fraction supplies a nonzero solution by multiplying both
parts by the locator of missed singles. As in the uniqueness proof,
$2u_0-z>d+1$. Every nonzero solution therefore has $Q_*\ne0$, and
$P_*B-Q_*N$ vanishes at at least $u_0>d+1+s$ sites. It vanishes
identically. Reduce any one nonzero solution. If it cannot be
represented with the required degrees, reject. For a genuine pole as a
section of degree $D$, the representation is unique up to scale.
This includes a polynomial of degree $d$ represented with constant $B$.

For a polynomial $f_4$ of degree at most $D$, cancellation can lose a hit.
Let $C_4$ count its joint matches on the covered sites and let $g$ count
holes with $f_4$ different from every primary. Reject if $f_4$ equals
a primary. Otherwise the exact test is $C_4+g\ge T$. Necessity follows
since at most one extra hit comes from a zero of $B$. For sufficiency,
$\ell=T-C_4\le g\le h$. As in the two-label case, the number $W$ of
triple sites where $f_4$ matches satisfies
$W\le2\ell-(5T-2n-3D)<2h=r$. Choose a missed triple $\xi$ and set
$B=X-\xi$, $N=Bf_4$. This restores one extra hit without losing a hole
or an ordinary label.

## The exact excess when test 1 fails

Let $M(e)$ be the maximum number of bad labels, $K$ the largest
capacity in test 2 (zero for no feasible allocation), and $I_3$
the indicator of success in test 3. If test 1 fails then
$$
                  \max(n,M(e))=\max(n+I_3,K).
$$
In particular, if the unrestricted first failure precedes $E_4$,
the worst pair at that count has **exactly $n+1$ bad labels**.

For the upper bound use all $n+k$ bad labels of an overrun, $k\ge1$.
The same quartic contains all their chosen sections simultaneously.
In the four-rich case and whenever $b\ge3$, the hole-filling proof
starts with at least $n+k+3\sum u_i$ slots and preserves $n+k$.
With three primary heads, $L=n+k-b\le V\le n$, so $k\le b$.
For $b=2$ the preceding proof uses only $L\ge n-1$. It constructs a
capacity of at least $n+16777221$, more than enough for $k\le2$.
For $b=1$ we have $k=1$ and test 3. For the reverse bound, if either
entry exceeds $n$, its construction realizes at least that entry.
This formula does not determine the maximum below budget.

## A finite rank test without enumerating field elements

All three tests can use only site choices and linear algebra, with
univariate root finding for the last test. For test 1 use the
[three-fiber matrices](quarter-three-head-root-score.md#a-rank-test-using-only-subgroup-sites).
For test 2 enumerate partitions of the four indices at the sites.
There are 15 partition types. For each type use integer counts of the
choices of block or hole, summing to its multiplicity. The four core
totals and the capacity are linear in these counts. It suffices to
impose equality within each block and inequality between different
blocks on the polynomial evaluations. Require each pair of indices to
be separated somewhere. For homogeneous equality matrix $M$, each
inequality row must raise the rank when appended separately. This is
also sufficient. The forbidden proper subspaces of the kernel number
at most $6n$, less than the field order, and cannot cover it.

For test 3 choose the primary partitions, owners and $t$ sites to
count. Set $f_1=0$ by translation, subtracting $Bf_1$ from $N$.
The unknowns are coefficients of $f_2,f_3,N$. At a selected covered
site impose the one linear equality $N=Bf_i$ for an owner $i$, and at
a selected hole impose all three inequalities $N\ne Bf_i$. Include
the primary partition constraints and require each pair separated
somewhere. The same separate rank tests apply for fixed $B$.

It remains to consider $B=1$ and $B=X-\xi$ up to scale. For the latter
case compute the generic equality rank $k$ over the rational function
field in $\xi$. Choose a nonzero $k$-minor $P(\xi)$, taking $P=1$ for
$k=0$. If every inequality row raises the generic rank, take one
nonzero augmented minor per row. Each chosen determinant has degree
at most $k+1$, since all entries are affine in $\xi$. Outside their
zeros, those of $P$ and the ordinary grid sites, every rank test passes.
Fewer than $(6n+1)(n+1)+n$ field elements are excluded, below the first
prime. If some row fails generically, its augmented rank is at most $k$
at **every** specialization. Only the roots of $P$ can then work.
Test them individually, excluding ordinary sites. This leaves at most
$k$ candidates, obtainable from the gcd of $P$ with $X^p-X$ over the
prime field by modular powering and factorization. The site enumeration
is still exponential.

## The first four-head count

At **469762049 errors**, if test 1 fails and there is an overrun, two
full pencils of degree **201326591** must occur together. Each has
three disjoint full fibers in the designated subgroup. A fiber of the
first and a fiber of the second overlap in **134217728 or 134217729**
sites. The four-head cross ratio has degree **268435457 or 268435458**
and at most one missing root across its three fibers.

To see this, put $s=n/16$, so $T=9s-2$. By the cutoff only test 2
can remain. Write $p_{ij}$ for the intersection size of cores $i,j$
and $\Delta=6D-\sum_{i<j}p_{ij}$. Each edge has deficit $D-p_{ij}$
at least zero. There must be a hole. The identity
$I=2A-3n+3v_0+v_1+v_4$ gives
$$
        2(A-4T)+3v_0+v_1+v_4+\Delta=4 .
$$
Hence every core has size $T$, $v_0=1$ and $v_1+v_4+\Delta=1$.
Now $J=4s-6+v_1$, $v_2=12s+5-2v_1+v_4$. Put $g=2D-J-m$.
Then $v_2-g\le R\le3m$ yields $2g\le\Delta\le1$, forcing
$g=0$, $m=4s+2-v_1$ and $3m-R\le\Delta$.

Omit an index $i$ so that the remaining triangle has all edges full and
$i$ owns no single. If there is a deficient edge, take either endpoint.
Otherwise at least three indices work. Let $t_i$ count triple-owned
sites omitting $i$. Summing the three incident intersections at $i$ gives
$$
       3D-\Delta=T+v_3-t_i+2v_4 .
$$
Thus $t_i+v_4=s-1$. On the remaining triangle every edge difference
has $D$ distinct grid roots, exactly the corresponding joint
intersection, and degree $D$. Its three differences have common
locator precisely on those $s-1$ common sites. Removing it gives a
degree-$3s-1$ pencil with three full fibers. For two allowed omissions
$i,j$, the shared edge has $D$ roots before removing either locator.
The locators intersect in the $v_4$ fourfold sites. The surviving
fibers therefore overlap in $D-2(s-1)+v_4=2s+v_4$ sites.

## Scope of verification

[Polynomial cancellation](../../../ArkLib/Research/ProximityGap/Frontier/QuarterCrossRatioScore.lean)
is proved in Lean for actual finite sets and arbitrary multiplicities.
[Fourth-word lemmas](../../../ArkLib/Research/ProximityGap/Frontier/QuarterFourthWord.lean)
verify the degree and score implications, deficit and two-label
inequalities, the determinant and recovery arguments, and the final
integer cutoff. [Local and numerical checks](../../../scripts/probes/probe_quarter_fourth_word.py)
also test site partitions, degree accounting and the adjacent integer
profiles. The passage from MCA witnesses through the quartic
classification, the site model and the reconstructions here are written
proofs. The rank systems have not been solved on the production grid.
The existing [width theorem](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean)
transfers the decision to every positive width.
