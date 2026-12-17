# Nested discriminants for the last regular factors

This is the terminal step of the [shared rank proof](mca-clipped-rank.md).
Keep $A=728120000$, $D=536870911$, $n=2^{30}$ and $\gamma=A-D$.
Let f be an assigned third-order irreducible of height $h\le1499$,
index w and jet degree d in the table below. Its largest third
exponent is $\ell$, and its largest grade $t+x$ is $t_0$.

| w | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum d | 35 | 33 | 32 | 29 | 27 | 23 | 19 | 12 |

**Terminal lemma.** Fewer than $wB/48$ chosen labels are strictly
assigned to f and regular on the product F of all assigned third-order
factors.

## 1. Why change the discriminant?

The coefficient controlling local contact can have factors of several
multiplicities. Applying a discriminant to each multiplicity group
loses all pairs of roots in different groups. Instead, take the
squarefree product of all factors with multiplicity at least i,
once for each i. This still spends each factor exactly as often as
it occurs. Now a pair from different groups contributes at every
shared level. The larger degree of a layer makes the coefficient
in the discriminant estimate smaller, so neither arrangement is
uniformly better. The choice can depend on the whole multiplicity
partition, which belongs to f and is fixed before any site is tested.

For example take $(w,d,\ell,t_0)=(4,13,1,15)$, top length two,
removed degree one, and groups of degree two at multiplicity one
and degree four at multiplicity two. The layers have degrees six
and four. At outer caps $(220000000,8139,4200,1140,10440)$, intercept
6157 and slope 213 the normalized minimum changes from $-299565$ to
$123850$ with only this change of grouping.

## 2. A determinant on the quotient

Work with primitive representatives as in the shared rank proof.
On every label under consideration f vanishes identically and its
last jet partial is nonzero. Write $\delta=\Delta(f)$ and
$g_y=\nu_y(f)$ for the free order at site y. Use a space of
monomials with caps $(H,V,W,L,B_4)$ on scalar-plus-jet degree,
jet degree, index, third exponent and $t+x$. Zero in the last
entry means the cap is absent. For the inner space subtract the
actual $(h,d,w,\ell,t_0)$ in the active coordinates. Additivity of
the maxima identifies the multiples of f in the outer space with
f times the inner space.

Let the populations be $N,K$, with jet-degree moments $J,J'$,
$M=N-K$, and free chart ranks $R,R'$. For exponents $(s,i,j',l)$
on the jets put $x=i+j'+l$, $t=x+s$, $e=W-i-2j'-3l$, $a=L-l$
and $p_0=\min(s,e,B_4-t-x)$, omitting the last entry when inactive.
By the [exact flag ranks](mca-mixed-graph.md) §6 and the
[fourth-grade restriction](mca-full-variations.md) §5, put

    gain = min(3p₀, 2p₀+a, floor((6e+3i)/4), floor((4e+2i+a)/3), e+i+a, e+i+j'),
    R(q) = Σ (H+1−t) max(0,q−s−gain).

Do the same inside. Centering the value jet preserves the caps.
At each centered degree t one may remove the common power
$\max(0,2t-B_4)$ of that jet when the last cap is active. This
explains the restriction on $p_0$ also on the subtracted side.

If there is no proper section vanishing on all retained labels,
choose M independent evaluation rows there. Otherwise we already
have the required section. The [signed determinant](mca-shared-price.md)
§2 compares complementary minors. Primitive multiplication at finite
primes and injective top-weight multiplication at infinity give
degree at most $D(J-J')-K\delta$. At y, with $m_y$ of the rows marked,
the order is at least

    m_y q − R(q) + R′(q−g_y).

Here q can vary with y. Multiplication embeds the inner filtration
shifted by $g_y$ and every evaluation row kills the image. Fix
$\theta=\lfloor K/M\rfloor$ computed at height 1499. Both scalar
ranges reach their jet caps. With fixed local data the inequalities
below, including $0<\theta M\le K$, are affine in h. Check them at
$d$ and 1499 **before** minimizing over local choices.

In a direct comparison put $z=\max(4,d)$ and

    b = m + floor((θ(735z+450)+500)/1000),    q = b−θg_y,

where m is the profile scale. The [third commutator](mca-third-quotient.md)
§2 gives $\delta\ge zD$ in the small-degree case. The nonzero
separant gives $\sum_{\rm marks}g_y\le\delta+\gamma$ by root counting
after one derivative, and primitivity with inverse chart substitution
gives $0\le g_y\le d+w$. Test throughout that range

    M(bA−θγ) + (K−Mθ)zD − D(J−J′) − n(R(q)−R′(q−g_y)) > 0.              (S)

Summing over y and using A marks per row contradicts the degree
bound. The remaining cases use a different local comparison.

## 3. A degree credit averaged over the grid

Take a nonzero coefficient $H_0(X,Z,Y_0)$ of a highest-index
positive-jet monomial of shortest length j as in
[whole Newton edges](mca-mixed-graph.md) §5. Over the rational
function field in Z factor it as

    H₀ = C₀ Q ∏ P_m^m.

Use X content $C_0$, placing scalar content there on lifting.
Put all primitive linear ordinate factors into Q. For each nonlinear
irreducible of multiplicity b put it once into $P_{\min(j,b)}$ and
the remaining copies in Q. Here m is a multiplicity. The $P_m$ are
pairwise coprime squarefree groups of ordinate degrees $r_m$ either
zero or at least two. Put $\lambda=\deg_{Y_0}Q$. Then

    Σ m r_m ≤ min(d−j,t₀−2j)−λ.

The partition, removed degree, intercept and section are fixed for f.
Remove labels where Q vanishes on the witness at a cost of at most
$2(2k-1)d\cdot1499$ by the [locator estimate](mca-mixed-graph.md) §4,
which uses the original full nonjoint support. At site y write
$a_y$ for the ordinary order of Q in $(X-y,Y_0-L_y)$.
By primitivity $0\le a_y\le\lambda$, and specialization at each
remaining witness gives $\sum_{\rm marks}a_y\le\Delta(Q)$.

For each nonempty squarefree group P of degree v, extend the order
at y to a splitting field over the rational function field in X.
The coefficient field here is infinite, since it contains the
algebraic closure of the constant field. Use the centered variable
$U=Y_0-L_y$, write $P=a\prod_i(U-r_i)$ and clip $\nu(r_i)$ to
$x_i\in[0,1]$, assigning one to a zero root and zero to a pole.
A reduced slope $u/(u+v')$
strictly between zero and one occurs in packets of $u+v'$ equal
valuations. Here is an elementary proof which also identifies a nonzero
coefficient at every cut. Temporarily use
$w_i=\min(\nu(r_i),1)$, retaining negative values. For $0\le t\le1$
select the constant term from exactly those factors with $w_i<t$.
At this fixed cardinality the selection uniquely minimizes the sum
of the orders, because any different selection replaces a strictly
smaller value by one at least t. All selected roots are nonzero
and their orders are exact. Hence the term survives in Vieta's
formula, and the resulting coefficient has order

    ν(a) + Σ_{w_i<t} w_i.

Its ordinate is the number of remaining factors. For every
selection the order plus t times the ordinate is at least
$\nu(a)+\sum_i\min(w_i,t)$, with equality at our selection.
In particular the cut at zero gives the minimum coefficient order.
It is zero for primitive P since the centered substitution is
invertible modulo $X-y$. Subtracting that order shows that at a
positive cut the horizontal coordinate is $\sum_{x_i<t} x_i$.
Both coordinates are integers. Between t and the next distinct
score above it (or one), the horizontal difference is t times
the number of occurrences of t. Thus the reduced denominator of
each proper fractional score divides that count. Multiplying the
exposed coefficients adds the two coordinates, since at the
largest ordinate of a minimizing face only the largest ordinates
can contribute.

Let $L_y(P)$ be the sum over
ordered pairs of distinct root indices of the smaller clipped
valuation.

Here is why the order of the discriminant dominates $L_y(P)$ even
when a root has a pole. Choose a constant t for which all
$m_i=\nu(t-r_i)$ are nonpositive. Each root excludes at most one
constant, since the difference of two distinct constants has order
zero. All the $m_i$ are finite. Evaluation at $U=t$ gives
$\nu(a)+\sum_i m_i\ge0$ by integrality. If $x_i>0$, then
$x_i+m_i\le\nu(r_i)$. For $x_i=0$ the same bound follows by writing
$r_i=t-(t-r_i)$. Hence for $i\ne j$,

    ν(r_i−r_j) ≥ min(x_i+m_i,x_j+m_j) ≥ min(x_i,x_j)+m_i+m_j.

Sum over ordered pairs. Each $m_i$ occurs $2v-2$ times, so the
leading coefficient term $(2v-2)\nu(a)$ pays for the entire loss.
The roots are distinct since the group is squarefree and its degree
is below the characteristic. Thus the discriminant is nonzero.

For example, at zero take $P=(XU-1)(U-X)(U-2X)$ in characteristic
greater than two. The sum of the orders of the ordered differences
is $-2$, while the leading coefficient adds four. This gives equality
with the clipped pair sum two. Set

    credit_y(P) = vD + floor(α_v (L_y(P) − v(v−1)/2)).

For v from 2 through 13 use $\alpha_v=\min(D/(v-1),2D/(3i_v))$ with
$i_v=1,2,2,3,4,4,5,6,7,7,8,9$ respectively. At $v=10$ always use
$D/9$. At $v=9$ use $D/8$ when $w=5$.
For larger v use $D/v$. In each case $2\alpha_v(v-1)\le n$.
Indeed write $\Delta(P)=vD+E$ with $E\ge0$. The discriminant degree
is at most $(v-1)(2\Delta(P)-vD)$ by its ordinary and weighted
homogeneities. As $D/n<1/2$, the mean credit is at most

    vD + α_v (v−1)(v(D/n−1/2) + 2E/n) ≤ Δ(P).

Either use the sum of $m\,\mathrm{credit}_y(P_m)$ or take

    T_i = ∏_{m≥i} P_m,     1 ≤ i ≤ max{m : r_m>0},

and sum the credits of $T_i$. Each layer is squarefree and their
product reconstructs the entire nonlinear product. This also covers
the empty product by using no layers. With $c=\operatorname{ord}_y C_0$
let $C_y$ be the chosen sum plus $jD+nc$. For either choice, fixed
globally, additivity gives

    average_y C_y ≤ δ − Δ(Q).

Taking the better credit separately at each site would not follow
from these two mean inequalities.

## 4. Contact using whole Newton edges

For a nonzero centered term $T^a U^s$ of $H_0$, with $U=Y_0-L_y$,
use the [coefficient recovery](mca-mixed-graph.md) §5 to get

    g_y ≤ a + s + t_j(a).

Here are the bounds used in the replay. Fix the total letter count
N and outside T exponent $a+N-w$. Enlarge the column set to all
positive letters $(i,j',l)$ with index in $[w-a,w]$ and $l\le\lfloor
w/3\rfloor$, excluding lengths below j at index w. After scaling
the columns are

    (v−W+B−J)^(N−i−j′−l) v^i W^j′ B^l.

Weight the outputs W,B,J by 1,2,3. Set the first linear form to one
and eliminate v. Independently, set v to one and multiply through
by the common unit $(1-W+B-J)^{w-N}$. The rows through weight
$w-j+t_j(a)$ must span every target coordinate at index w and
length j. Indeed the original T exponent is the outside exponent
plus the output weight. The enlarged set only makes recovery harder.
It stabilizes at $a=w$. The replay verifies both bases by integer
elimination at the stated cutoffs, including $\min(a,j)\le t_j(a)\le j$.
The elimination factors are units in the field range used here.

Combine the positive clipped valuations of the groups with their
multiplicities. At each distinct fractional value and at one, let
$x_0$ be the sum strictly below it and $y_0$ the number at or above it.
Packet lengths make these integers. Define

    x = min [c + x₀ + y₀ + t_j(c+x₀)].

These are entire lower vertices, so no coefficient in the interior
of an edge has to survive. To justify removing Q, write $H_0=QP$,
where P includes the content. Put $R=P_j$, or one if that group is
empty. Then $R^j\mid P$ and $Q\mid L R^N$ for some N and a product
L of primitive linear factors, with repetitions allowed.

If Q has a nonzero pure term $U^{a_y}$ at T order zero, this
term is the largest ordinate of minimum weight at every cut through
one. Thus at a vertex $(u,v)=(c+x_0,y_0)$ of P, multiplication
gives a nonzero coefficient at $(u,v+a_y)$.

Otherwise let r be the ordinary order of R. The pure term $U^r$
of R must also vanish. Indeed every primitive linear factor has
such a pure term at its ordinary order, either zero or one.
Having this term is multiplicative and passes to divisors, since
ordinary initial forms multiply and their restrictions to $T=0$
multiply in a domain. At the chosen cut each copy of R now either
spends at least one horizontal unit or has total degree at least
$r+1$. All copies choose the same extreme term. Thus either
$u\ge j$ or $u+v\ge\operatorname{ord}_y P+j$. Since
$t_j(u)\ge\min(u,j)$, either case gives
$u+v+t_j(u)\ge\operatorname{ord}_y P+j$. Apply coefficient recovery
to an ordinary initial term of $QP$, using only $t_j\le j$.
This gives $g_y\le a_y+u+v+t_j(u)$ in both branches and hence
$g_y\le a_y+x$. The argument works for repeated factors without
a separability assumption on Q.

Take the profile and the positive intercept b specified by the
certificate for the global data of f. For each $0\le a_y\le\lambda$
put

    q = b−θa_y,   v = q−a_y−floor((735(d−λ)+500)/1000),
    σ = R′(v+1)−R′(v).

The checks give $0<v\le q$ and $0<\sigma<K$. Convexity and
monotonicity give
$R'(q-g_y)\ge R'(v)+(q-v-a_y-x)\sigma$ with zero rank for
nonpositive orders. Summing the marked terms contributes at least
$M(bA-\theta\Delta(Q))$. Since $\Delta(Q)\ge D\lambda$, §3 gives

    Kδ−MθΔ(Q) ≥ K average_y C_y + (K−Mθ)Dλ.

Hence the following pointwise test contradicts the determinant bound
after summing over the grid.

    M b A + (K−Mθ)Dλ − D(J−J′)
      − n(R(q)−R′(v)−(q−v−a_y)σ) + K C_y − nσ x > 0.                 (N)

At $c\ge j$ the formula for x has saturated its last term. Increasing
c by one costs $n\sigma$ and adds $nK$, so it suffices to check
$0\le c\le j$. Minimize over the permitted local packets at each
height endpoint. Only the averaged inequality was used to control
the global degree.

## 5. Bounding the labels

The resulting nonmultiple vanishes on every retained point. For
$w\le5$ use the [free linear graph](mca-shared-price.md) §6 and
[its index-five form](mca-mixed-graph.md) §7. Put $d_0=\max(d,6)$.
Clearing L powers of the separant gives a nonzero equation with caps

    U=(H+1498L,V+(d₀−1)L,W+(w−3)L).

Use $Y=(1498,d_0-1,w-2)$ at indices three and four and
$Y=(2996,2d_0-2,5)$ at five. The cost is the ceiling of
$(k+4)^3 D_U P_4(Y)/4$ where $D_U$ denotes the directional derivative
and $P_4(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8$.

For $6\le w\le10$ put $d_0=\max(d,12)$, $y=(1499,d_0,10)$ and
$U=(H,V,W)$. Use the [graph cubic](mca-clipped-rank.md) §4 in three
grades. Take the ceiling of

    (k+4)³ [U,y,W(y)],    P₅(a,b,c)=c³(360b(2a−b)−330ac+85c²)/216,

where brackets polarize $P_5$ with that diagonal. Cut by the
auxiliary first and bound the proper f cut by y. Start directly
on the regular open of f since the last partial is nonzero on
every retained point. The strict factor supplies the short tests.
There is no multiplicity discount or further singular boundary.
Use the same terminal graph count for constant scalars and persistent
curves. In either regime add $2(2k-1)\cdot1499\,d_0$ for the locator
exception, even in a direct comparison. Each resulting price is
strictly less than $wB/48$.

## 6. Exact replay and formal coverage

Run the [terminal replay](../../../scripts/probes/probe_mca_nested_discriminants.py)
with Python 3.12 and assertions enabled. It enumerates the triples,
then the admissible global data for the Newton tests. Since
$w\le2d+\ell$, five triples of the enclosing box are impossible.
At index three the third-order term forces j equal to one. At
index six with $\ell=1$ two positive letters cannot give index six.
Otherwise allow $\lceil w/3\rceil\le j\le\min(w,d)$ and
$\max(d,2\lceil w/3\rceil)\le t_0\le d+w$. These ranges deliberately
include some unrealizable data.

The encoded choices specify profiles, grouping and intercepts. The
program generates the case ranges, recovers coefficients, evaluates
the lattice counts and verifies inequalities. Each record either
handles all its permitted partitions with one choice or descends to
a finer partition. In 62 records the nested comparison uses the
entire partition. The smallest margin is the floor of the surplus
divided by $Mb$ in (N) or $M(b-\theta)$ in (S). The final column
bounds each rounded price in millionths of its permitted load.

| w | Triples | Records | Tests | Margin | Price ppm |
|---:|---:|---:|---:|---:|---:|
|3|35|500|6450|11|255641|
|4|32|1930|19404|335|519691|
|5|31|3540|35258|2721|999703|
|6|55|17306|157304|119|997702|
|7|50|10199|114788|15|983836|
|8|41|10631|122838|16|967804|
|9|49|1336|17342|702|955334|
|10|26|26|996|524928|631023|

All 319 feasible triples, 45,468 records and 474,380 comparisons pass.
This proves the terminal lemma with the stated written inputs. The
margin measures the chosen comparisons and is not a bound on how far
the threshold can move.

[Lean on the nested products](../../../ArkLib/Research/ProximityGap/Frontier/McaNestedDiscriminants.lean)
proves squarefreeness under the factor conditions, multiplicity
reconstruction, cross-pair counts and the summed credit implication.
[Lean on the packets](../../../ArkLib/Research/ProximityGap/Frontier/McaRootPackets.lean)
proves the split monic resultant identity, its valuation bound and
the packet calculation. The [split chart](../../../ArkLib/Research/ProximityGap/Frontier/McaSplitChart.lean)
and [pole estimate](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleOrders.lean)
supply the leading coefficient correction above.
[Layer degrees](../../../ArkLib/Research/ProximityGap/Frontier/McaLayerDiscriminant.lean)
bound the global discriminant degree from coefficient weights.
The [grid theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaGridDiscriminant.lean)
combines these results for actual polynomial products, given their
weights, local splittings, normalized valuations and bounds on the
positive root scores. It proves nonvanishing of the discriminant
from the distinct roots. An independent [projective chart lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectiveShear.lean)
provides a simultaneous shear for primitive groups, preserving
ordinary orders. The grid theorem does not need the shear.

[Site valuations](../../../ArkLib/Research/ProximityGap/Frontier/McaSite.lean)
extend the order at $X-y$ to a fixed algebraic closure of $F(X)$
and construct the centered chart for every separable polynomial.
[Site credit](../../../ArkLib/Research/ProximityGap/Frontier/McaSiteCredit.lean)
therefore proves the grid inequality directly from the squarefree
coprime groups, weights, degree and characteristic conditions,
and total budget. [Newton cuts](../../../ArkLib/Research/ProximityGap/Frontier/McaNewtonCuts.lean)
prove the Vieta argument above. [Site packets](../../../ArkLib/Research/ProximityGap/Frontier/McaSitePackets.lean)
identify the clipped scores on the same chart and prove the
exposed coefficient statement for arbitrary powers of primitive
separable groups times nonzero content.
[Packet unions](../../../ArkLib/Research/ProximityGap/Frontier/McaPacketUnion.lean)
add the widths before evaluating the pair sum of a layer.
[Removed factors](../../../ArkLib/Research/ProximityGap/Frontier/McaRemovedFace.lean)
bound the sum of ordinary orders at marks and transfer the absence
of the pure term. Finally [contact at each cut](../../../ArkLib/Research/ProximityGap/Frontier/McaContactCut.lean)
combines this with the actual vertices under the stated divisibilities
and coefficient recovery inequality. Extraction of the groups from
the jet coefficient, the recovery matrices and the geometric counts
still use written arguments. An independent
[finite-dimensional proof](mca-signed-dimension.md) gives the summed
signed comparison in Lean under the kernel and local rank hypotheses.
