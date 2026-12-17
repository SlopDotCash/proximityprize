# A second count excludes 159 active quotient sites

Let $n=2^{30}$, $D=536870911$, $A=549453955$ and
$B=154095187621958656428822154526901524485$. On a smooth multiplicative
grid in characteristic zero or $p>100n^2$, let $M>B$ distinct messages
of degree at most $D$ agree with one word at $A$ or more sites each.
Mark exactly $A$ hits per label, at any positive finite interleaving
width. Let $r,s$ be the affine dimensions of messages and monic
complementary locators.

**Theorem.** If $r+s=134$, the common parameter has at least **160 active
values**, for every such marking. This strengthens the
[159-site bound](shift-growth-budget.md). It leaves the dimension-134
case and the unrestricted first failure open.

The new count puts the error products in a formal direct sum and
records how many slots are occupied by the message part. This lets us
use the locator relations as well as the message relations. A single
locator profile survives the resulting arithmetic without one extra
rank loss. We prove that loss using a strict inequality for two shifts
of a polynomial space.

## 1. Relation degrees and cuts

Use [common-agreement descent](common-agreement-quotient.md) and
[the first count](shift-growth-budget.md) after scalar packing,
translation and extension of constants. If the number of active values
is at most 159, it equals 159. Write $d,c$ for the intrinsic message
and locator degrees, $k=d-r+1$, $w=c-s$. We have
$$
 55\le r,s\le79,\qquad k\ge7,\qquad w\ge13,\qquad k+w\le22.
$$
The last condition uses $d+c+4=137+k+w\le159$. Keep $d+c+4$
active values with word $y$, messages $p_i$ spanning $U\subset P_d$
and locators $Q_i$ spanning $V\subset P_c$ of dimension $s+1$.
Nonzero $Q_i$ at a site implies a hit there. The same field
normalization makes both polynomial series base-point-free and
birational on the parameter line.

For any such space of dimension $l+1$ use the minimal relation degrees
$m_i$ of [the first count, Section 3](shift-growth-budget.md#3-cut-away-the-linear-relations).
Its **profile** here is the sorted tuple $p=(m_1-1,\ldots,m_l-1)$,
including zeroes. For degree $j$ we have
$$
 H_j(p)=\sum_i(j-p_i)_+,\qquad
 \dim CP_j=\dim C+j+\sum_i\min(j,p_i),                      \tag{1}
$$
where $H_j$ is the dimension of the relations with coefficient degrees
at most $j$ on a basis of $C$. Equivalently these are the tuples
$(v_0,\ldots,v_j)$ in $C^{j+1}$ with
$\sum_{a=0}^j X^a v_a(X)=0$.

The sum of the entries is the series degree minus $l$. Indeed for
large $j$ multiplication fills the ambient degree bound. Two coprime
binary forms of the series suffice, by dimension and counting their
common multiples. Such a pair exists because the series has no base
point. In particular the sums for $U,V$ are $k,w$ respectively.

Cut $V$ by $j-1$ independent generic points for $1\le j\le s$.
After removing the prescribed linear factors, the series has no
base point. This is the
[generic secant-span lemma](secant-rank.md#2-generic-roots-of-a-birational-series)
applied to at most $s-1$ points. A prescribed point is simple for
some surviving section: impose the other points first and use the
independence of value and derivative at a fresh point on two independent
sections. The degree is below the characteristic in positive
characteristic, so a nonconstant ratio has nonzero derivative.
Removing common factors does not affect relations. Thus the profile
after these cuts has length $s+1-j$ and still sums to $w$.

### A transition rule

Suppose $p$ of length $l\ge2$ is followed by $p'$ after one more
generic cut. If $p_1=0$ the new profile just deletes a zero. Indeed
one can interpolate this cut in the space of $f$ with $f,Xf\in C$,
and [shift shortening](shift-growth-budget.md#3-cut-away-the-linear-relations)
gives equality of all the growth increments.

In general, for $1\le i<l$,
$$
               \sum_{a=1}^i p'_a\ \ge\ \sum_{a=2}^{i+1}p_a. \tag{2}
$$
A nonzero relation of least degree $p_1+1$, regarded as a vector of
polynomials in the multiplier variable, stays nonzero when its entries
from $C$ are evaluated at the fresh point. Its shifts through degree
$j$ have independent evaluations, being successive monomial multiples
of one nonzero polynomial. The kernel of evaluation consists exactly
of the relations on the cut series. Hence
$H_j(p')\le H_j((p_2,\ldots,p_l))$ for every $j$. For any sorted
nonnegative tuple $q$ the sum of the first $i$ entries equals
$\max_{j\ge0}(ij-H_j(q))$, attained at $j=q_i$. This proves (2).

## 2. The first count with the zero-degree term retained

Write $p_U,p_V$ for the positive parts of the two profiles, and
$g(p)=\sum_i\min(3,p_i)$. Applying subspace separation to each side
in turn, using degree-three multipliers, gives
$$
 M\binom{s+3}3\le\binom{140+g(p_U)}s,\qquad
 M\binom{r+3}3\le\binom{137+g(p_V)}r.                         \tag{3}
$$
For $b=r-|p_U|$ and $m=c+3$ the
[shifted locator count](shift-growth-budget.md#4-price-each-relation-in-the-symmetric-tensors)
gives
$$
\begin{aligned}
 M\binom{b+3}3\le{}&
  [z^m]\,(1-z)^{-b-1}\prod_{e\in p_U}(1-z^{1+e})^{-1}\\
  &-\binom{b+m}b+\binom{b+s+3+g(p_V)}b .                    \tag{4}
\end{aligned}
$$
In fact $b-1$ generic cuts remove exactly the zero entries from the
message profile. At message degree zero the image lies in the symmetric
tensors of order $b$ on $VP_3$, of dimension given by (1).
The second line substitutes this for the full $P_m$ term. All higher
degrees retain the old bound.

## 3. Reverse the count with a formal received-word slot

Use the direct sum $E=P_{d+3}\oplus P_3$ and the subspaces
$$
                 E_i=\{(p_i h,h):h\in P_3\}.
$$
At site $x$ use the linear form $(f,h)\mapsto f(x)-y(x)h(x)$.
These forms and the evaluations on $V$ satisfy the
[subspace separation conditions](shared-locator-rank.md#restriction-to-whole-subspaces)
for the pairs $E_i,\langle Q_i\rangle$. The forms vanish in matched
products. On the nonzero positions of $Q_i$, $p_j-y$ is nonzero
at least four times when $j\ne i$. A nonzero cubic cannot erase them all.
The argument applies to linear forms on the abstract direct sum even
if the full evaluation map has a kernel.

The homogeneous restriction map in degree $s$ from $E$ to the label
spaces is therefore onto. Dually the symmetric tensors of order $s$
on the $E_i$ are independent in their sum inside $E^{\otimes s}$.
Here symmetric tensors are invariants, the duals of homogeneous forms.
We can attach $b$ copies of the locator for **any** $b\ge1$ and retain
injectivity:
$$
       (F_i)_i\longmapsto\sum_i F_i\otimes Q_i^{\otimes b}.
$$
Indeed a linear functional nonzero on all the $Q_i$ contracts the
extra slots to nonzero label weights.

Project to the component with $j$ polynomial slots and $s-j$ multiplier
slots of $E$. By symmetry one ordering suffices. Intersect the kernels
successively for $j=0,\ldots,s$. On the kernel of preceding components
every diagonal between a polynomial slot and a locator slot vanishes.
To see this, take the component with that polynomial slot replaced
by a multiplier slot. It is zero. In those two slots apply the linear
map sending $h\otimes Q$ to $yhQ$ modulo the grid vanisher. On label
$i$ this gives $p_i hQ_i$ exactly since the total degree is below
$d+c+4$. This is the diagonal of the component under consideration.

Let $p^{(j)}$ be the locator profile after $j-1$ generic cuts,
starting with all the zero entries included. For $j\ge1$ the image
is in the tensor product of the symmetric multiplier tensors of order
$s-j$ with $W_{b,j}(V,P_{d+3})$, in the notation of
[the first count](shift-growth-budget.md#2-keep-a-whole-symmetric-power-on-each-label).
Use its contraction bound at fixed degree $b$. Adding the degree-zero
component gives
$$
\begin{aligned}
 M\binom{s+3}3\ \le{}&
 \binom{s+3}3\binom{s+b}b\\
 &+\sum_{j=1}^s\binom{s-j+3}3
 \sum_{|\alpha|=b}
   \binom{d+3+j-\sum_i(1+p_i^{(j)})\alpha_i}{j}.              \tag{5}
\end{aligned}
$$
Only nonnegative multiplicity vectors occur and a charge above
$d+3$ contributes zero. This argument uses one more filtration after
the direct-sum separation. No linear map recovering locator products
from a message alone is assumed.

## 4. Why seven quadratic relations must lose at least two dimensions

The sole profile requiring an additional cut condition is
$$
  (r,s,k,w)=(70,64,9,13),\qquad
  p_V=(1,1,1,1,1,1,1,3,3).
$$
Here $c=77$. The full locator space has dimension 65 and
$\dim VP_1=75$, $\dim VP_2=78$. Cut away the 55 zero entries.
The remaining space of quadratic relations has dimension seven.
We claim that after one further generic cut it has dimension at most
five.

Suppose evaluation at this next generic point has rank one on the
seven-dimensional space of triples $(v_0,v_1,v_2)$ satisfying
$v_0+Xv_1+X^2v_2=0$. Rank zero is impossible. All two-by-two minors
of evaluated triples vanish identically as polynomials. Consequently
the triples have a common projective direction over the rational
function field.

This direction is independent of all 55 cuts. Adjoin the 56th point.
The surviving six-dimensional space is contained in the spaces for
every choice of 55 of these 56 points. By permutation of independent
indeterminates each such space has a single projective direction.
A nonzero common triple identifies all the directions. Normalize by a
nonzero coordinate. Each ratio lies in every rational function field
omitting one of the 56 indeterminates, so it lies in the field of
the original constants and $X$. This is the
[rank-one descent argument](pp26-curvature.md#3-rank-one-descent-and-the-sharp-concavity-profiles)
applied to triples.

Write the direction in primitive polynomial form $(a_0,a_1,a_2)$ and
let $S$ be the span of its entries. All polynomial triples in that
direction are polynomial multiples by coprimality. The space
$$
                 J=\{f:fS\subset V\}
$$
has dimension $55+7=62$. Indeed each generic cut imposes one point
condition on $f$ because the entries have no common zero, and the
remaining dimension is seven. The direction satisfies
$a_0+Xa_1+X^2a_2=0$, so $2\le\dim S\le3$.

For nonzero $a,b\in S$, $aV\cap bV$ contains $abJ$, giving
$\dim(aV+bV)\le68$. Choose a coprime pair of full degree in $S$,
possible over the infinite field by avoiding the finitely many roots
of the first member. The [pencil chain bound](../../../ArkLib/Research/ProximityGap/Frontier/PrizeHeightloss.lean)
with 21 steps bounds their degree by three:
$$
          65\le3\cdot21+\max(0,78-21\deg b).
$$
If $\dim S=3$, adding two multiples to the first costs at most three
dimensions each. Thus $\dim VS\le71$. Use the multiplier spaces
$Q_i S$ against the error lines. Degree at most three gives crossing,
so $M\binom{72}2\le\binom{140}{70}<B\binom{72}2$, impossible.

If $\dim S=2$, express the triple in a basis $a,b$. The displayed
quadratic relation gives a nontrivial relation between $a,b$ with
coefficient degrees at most two, hence both have degree at most two
by coprimality. Degree one is impossible since $\dim VP_1=75>68$.
In degree two an invertible binary coordinate change takes the pencil
to $\langle 1,X^2\rangle$ after dehomogenization. Indeed the line of
quadratics contains a square over the algebraic closure, by the
discriminant. Take that square to be $X^2$. The other member has
nonzero constant coefficient by coprimality, so adding a multiple of
$X^2$ makes it a second independent square, by completing the square.
This uses characteristic different from two. Binary changes preserve
the product dimensions, including those with $P_1,P_2$.

Now $V\cap XV$ has dimension 55. Its containing space
$(V+X^2V)\cap XV$ has dimension at most $68+65-78=55$, forcing
equality. But the latter space also contains $X(V\cap XV)$.
A nonzero bounded-degree polynomial space cannot be stable under
multiplication by $X$. This proves the claimed extra loss.

## 5. Exhaustion and verification

[The exact verifier](../../../scripts/probes/probe_dual_shift_growth.py)
enumerates 360,050 initial profile pairs over the allowed dimensions
and degrees. Equations (3) and (4) leave 387 pairs and 188 distinct
inputs to (5). For each $b=1,\ldots,8$ it maximizes the sum along a
chain of allowed transitions using (2), the constant profile sum,
the exact zero deletion and the extra loss above. Taking the minimum
of these eight upper bounds is valid even though different chains
may realize the maxima. Repeated weights in (5) are separate choices.

| $r$ | Profiles | Largest integer population bound |
|---:|---:|---:|
| 64 | 27 | 109338713639239458679219816381502812672 |
| 67 | 24 | 147779877945595656873089402020063334290 |
| 68 | 38 | 139484602598637305371544779098196831383 |
| 69 | 57 | 127429790232877528480010741663638674249 |
| 70 | 21 | 152659638155004733764806558440416294671 |
| 71 | 21 | 123694056711863902883138554207990284886 |

All are below $B$. Omitting the extra loss leaves exactly the profile
in Section 4 at 162472969153514373209461301369199325325. Applying it
reduces that profile's bound to 151596702282171134151289385424174691278,
using $b=3$ in both computations.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DualShiftGrowth.lean)
checks the general strict shift inequality, its application at dimensions
65, 75 and 78, the pencil height bound and the numerical contradiction
with three multipliers. The two counts, generic cuts, direction descent,
reduction to a quadratic pencil and the computer-assisted exhaustion
are written arguments. The verifier includes direct multiset enumeration
and checks the transition test against the nullity inequalities on small
partitions.

~~~sh
python3 -B scripts/probes/probe_dual_shift_growth.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DualShiftGrowth.lean
~~~
