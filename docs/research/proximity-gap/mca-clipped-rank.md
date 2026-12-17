# Charging a moving intersection once across all third-order factors

At half rate put $n=2^{30}$, $k=2^{29}$, $D=k-1$, $A=728120000$ and
$\gamma=A-D=191249089$. The field is prime, of size at least the
BLS12-381 scalar prime. Use any injective grid and any positive
interleaving width. The minimum bad-label budget at tolerance $2^{-128}$ is

    B = 154095187621958656428822154526901524485.

Together with the [terminal comparison](mca-nested-discriminants.md),
the written proof gives safety through **345,621,824** errors, hence a
first failure of at least **345,621,825**. This improves
[partial restoration](mca-partial-restoration.md) by 765,000 errors.
The argument uses the earlier interpolation and graph estimates.
The numerical replay and Lean coverage are specified in §7.

## Why use a family of equations?

Forcing one low-weight auxiliary equation to avoid every factor of
the primary is expensive. A large interpolation space can lack such
an equation and still give useful information. At a given weight
cutoff the whole space has a greatest common divisor. On removing it,
the residual equations can still all vanish on a threefold. But then
two general members meet there with multiplicity at least the
**square** of their common order. Meanwhile the large rank forces
a substantial moving part in that same intersection. These two
demands compete for the same degree.

We exploit this at every cutoff. The new point relative to
[one moving primary](mca-moving-primary.md) is to sum rank bounds
across cutoffs while using the same set of witnesses throughout.
A witness can lie on several factors. Give them shares according
to their vanishing orders, then cap each factor's total share
independently. The shared intersection pays for all the retained
shares at once. A second application to the factors above their
caps reduces the problem to a small regular product. On that product
the cheaper single-section method works again.

## 1. Two interpolation spaces

Use [simultaneous projection and strict assignment](mca-full-variations.md)
§1. For each bad scalar keep a single witness, its original full
nonjoint support and A marked hits. Projection to one coordinate
combination over the original field is possible because, in width
$b$, the at most $p$ forbidden proper subspaces together contain
at most $p(p^{b-1}-1)<p^b-1$ nonzero vectors. At fewer errors, still
keep the entire original support for the persistence argument.

Work over $K=\overline{\mathbb F}_p(X)$ and write $Z$ for the scalar.
Use divided jets $Y_0,\ldots,Y_3$, with the equivalent ordinary jets
for total derivatives. At a site $y$ put $T=X-y$. For the received
line $L_y$ take free order in the chart

    Y₀ − L_y(Z) = T Y₁ − T² Y₂ + T³ Y₃ − T⁴ E₀.

For exponents $(c,s,i,j,\ell)$ put $x=i+j+\ell$, $t=s+x$ and
$I=i+2j+3\ell$. Let $\Delta$ give weight one to X, D to jets and
zero to Z. The six linear grades, their caps and the additional
interpolation restrictions are as follows.

    grades        c+t    t     I   t+x   j+2ℓ  2j+3ℓ     ℓ  j+ℓ
    primary b₀   7635  203    86   256     47     79    24   39
    auxiliary P     h 1356   574  1704    315    528   157  259

For interpolation replace $t+x$ by $t+2\lceil x/2\rceil$.
At orders $m=150,1000$ respectively impose $\Delta<mA$ and chart
order at least m throughout the grid. Write $N,J,R$ for population,
first jet-degree moment and the local rank bound. The
[mixed lifts](mca-mixed-graph.md) §1 give the following values.
Multiply the first triple by height plus one and subtract the second.

    150      3131601       375453523      130592985
           375453523     52273729297    10389317177

    1000  5607590891   4491281880287  1543719613942
       4491281880287 4170991647646899 819668124451492

All columns have positive site length $mA-Dt$. Thus the dimension
over constants is at least $\mathrm{net}=mAN-DJ-nR$. For the primary
this is 25,306,024,916,267. Factor a nonzero member over K, using
primitive polynomial representatives. Before removing repetitions,
assign each witness to one factor whose orders on its marks sum to
more than its weight. This follows by additivity, and site content
cannot be strict. The assigned factor vanishes identically on that
witness. Write F for the product of the distinct assigned third-order
factors $f_i$ and $e_i$ for their indices. Its six grades fit $b_0$.
The remaining assignments are counted separately in §5.

For $L\ge1$ let $r_L$ be the K-rank of the auxiliary space formed by
tightening the weight cutoff to $mA-(L-1)\gamma$. Then

    net ≤ γ Σ_L r_L.                                                    (1)

Indeed at weight d take the leading coefficient in each column of
jet degree t at site degree $d-Dt$, with zero below degree zero.
Its kernel lowers the weight by one. Independent leading vectors
over constants imply independence over K by clearing a relation and
taking the highest multiplier degree. Each band contains at most
$\gamma$ such layers. The ranks decrease and eventually vanish.

Every member of the K-span vanishes to order at least L in jet
displacements at fixed Z at each selected witness. For original
members this follows even with scalar displacements by
[full Taylor variation](mca-full-variations.md) §2. In particular a
first nonzero layer of order $u<L$ would have a coefficient of degree
below $(m-u)A$ vanishing to order at least $m-u$ at every mark.
Extend vanishing of the lower coefficients by K-linearity.
No chart condition is asserted on the K-span.
[Lean checks (1)](../../../ArkLib/Research/ProximityGap/Frontier/McaRankBands.lean)
for a finite-dimensional space of polynomial columns and arbitrary
nonnegative column shifts. Take cutoff $mA$ and shifts $Dt$.

## 2. Splitting the cost of the fixed divisor

Use only labels assigned to third-order factors. For such a label z
let $s_i(z)$ be the fixed-scalar jet order of $f_i$ at its witness.
These are finite by primitivity in Z. Their sum is positive. Put

    pᵢ(z) = sᵢ(z) / Σⱼ sⱼ(z),     mᵢ = Σ_z pᵢ(z),    cᵢ = eᵢ B/45,
    bᵢ(z) = pᵢ(z) min(1,cᵢ/mᵢ)   when mᵢ>0, otherwise zero.

For any nonempty subproduct G of F, use $\lambda(z)=\sum_{i\in G} b_i(z)$.
At a level with $r_L>0$ write the gcd of the system as

    D₀ ∏_{i in G} fᵢ^aᵢ,      gcd(D₀,G)=1,     u=Σ_{i in G} aᵢ eᵢ.

Choose a general residual member g after removing this gcd. The pair
$G,S D_0 g$ is proper for $S=\partial_3G$. Each factor has positive
third degree below p, G is squarefree and g avoids the finitely many
subspaces of multiples. For any integer $q\ge0$ put $g_q=2q+1$.
The desired payment at z is

    λ(z) (L − q(q+1)/g_q) − Σ_{i in G} aᵢ bᵢ(z).                     (2)

Off the second equation a positive share implies one simple G factor
at the point and $a_i\ge L$, so (2) is nonpositive there.

Consider a threefold C of the pair. An algebraic scalar on C gives
at most one label among K-points. If a jet partial of order below L
of any original member is generically nonzero, its proper cut contains
the selected witnesses there. Set both types aside. On the remaining
threefolds all system members have local order at least L. Indeed
complete Z by two jet coordinates to a transcendence basis. Over
their function field the plane point has residue degree bounded by
the product of the two total degrees, far below p by affine Bézout.
It is separable. The remaining jet coordinates give regular
displacements after separable extension. Vanishing of jet partials
through order $L-1$ therefore implies the stated local order. The
same argument identifies local and fixed-Z orders for each factor.
As in [higher variation](mca-higher-variation.md) §2 discard the
active separant boundary and the zeros of a product of one least
nonzero generic jet partial per factor of **all F**, including order
zero for missed factors. This product fits $b_0$. All $s_i$ then
equal their generic values on the selected points of C.

Put $s=\sum_{i\in G}s_i\ge1$, $d_0=\operatorname{ord}_C D_0$ and let t
be the minimum residual order. We have $L\le d_0+\sum a_i s_i+t$.
For $s_i>0$ with $i\in G$,

    λ − bᵢ/sᵢ ≤ (s−1)/Σ_all sⱼ ≤ (s−1)/s ≤ (s−1)/2.

The first inequality follows by bounding the other shares separately
and using $(1-1/s_i)b_i\le(s_i-1)/\sum_{\rm all}s_j$.
Plane intersection multiplicity dominates the product of orders.
Thus the fixed cycle $G\cdot D_0+\frac12\sum a_i f_i\cdot S$ contributes

    ≥ s d₀ + (s−1) Σ aᵢ sᵢ/2 ≥ λ(d₀ + Σ aᵢsᵢ) − Σ aᵢ bᵢ.

It remains to pay for t once, independently of the number of factors.

## 3. The residual intersection

Translate the five affine coordinates by a constant vector at which
some nonzero residual member is nonzero over K. This is possible
over the infinite constant field. Translate **after** forming all
orders, graph equations and incidence tests. Transport the loci and
equations together, fixing the three extra graph coordinates. This
preserves lengths, incidence and properness. Each support cap on the
base variables, also for each fixed monomial in the extra variables,
is downward closed. Translation and its inverse preserve each maximum.
The graph degrees against the base classes are unchanged as well.
Indeed the complete monomial system at any sufficiently divisible
interior rational cap is very ample and translation acts by an
invertible triangular matrix on it. Polarize and take limits for
the closed chamber.

This step is needed. Gcd one alone permits the span of two variables,
whose Newton segment misses the origin. Refining by that segment
would blow up the very affine center we need to count.

Let U be the convex hull of the residual supports in the translated
coordinates. Refine the primary toric fan projectively for U and
the actual unit cube T. Both contain the origin and lie in the
nonnegative orthant, so the original affine chart survives.
The residual system has no fixed divisor on this model. The affine
gcd is one and on each boundary ray some member attains the supporting
value with nonzero initial form. On the normalized graph of the
residual map let M be its moving class. It is generated by sections.
Its pushforward is U in divisor class. The pushforward difference
$U^2-M^2$ is effective and has coefficient at least $t^2$ along C
when $t>0$. Indeed two general residual members meet properly
downstairs, with at least that multiplicity. Upstairs the two
moving hyperplanes meet the exceptional locus in dimension at most
two, so no threefold over the base locus survives in their pushforward.
The cycles agree away from the base locus. This also handles an
empty moving intersection.

Write $R=M+T$, $U'=U+T$ on the graph, pulling back classes as needed.
The difference of squares is unchanged after pushforward by the
projection formula. Since $0\le\lambda\le1$,

    t²/g_q ≥ λ(t − q(q+1)/g_q)

by $(t-q)(t-q-1)\ge0$ for integers. The fixed cycle and
$(U'^2-R^2)/g_q$ together therefore pay the positive part of (2).
Their local coefficient is uniform on each retained threefold. Use
the full graph bound on that threefold once, assigning a point on
several components to one of them.

The rank forces

    R⁵ ≥ 120 r_L.                                                       (3)

Choose a basis with distinct leading exponents for the residual
system. Raise these sections to the jth power and multiply by cube
monomials with each exponent from 0 to $j-1$. In a common rational
trivialization the leading exponents lie in disjoint translated
boxes. Hence there are $r_L j^5$ independent sections of $jR$.
The leading Hilbert coefficient gives (3), including when the
original residual map has small image.

## 4. From degrees to a rank bound

Use the six caps $b=b_0$ in the index-86 row. Otherwise retain only
the first three caps with $b=(7635,203,w)$ for a graph index w bounding
G. Truncate all vectors accordingly. Use the
[projected graph cubic](mca-derivative-products.md) §§2–3

    v₃=(1,1,3,2,2,3),   ρ=(1,1,4,3,3,5),
    G₁=b+ρ−v₃,   E=G₁−v₃,   O=b−v₃,   I=E−ρ,   J₀=I−v₃,
    W(b)=E³ + O E² + O I E/2 + O I G₁/4 + O I J₀/6.

The open bound for C is $(k+4)^3 W(b)\cdot[C]$. The projection
calculation still applies to a threefold that is not a complete
intersection. Here it is important to have
equality of leading terms before extracting a mixed coefficient.
Give the graph segment, the two triangles and the terminal body
arbitrary positive rational multipliers. In the ample model of
their sum take the closure of the cylinder $C\times\mathbb A^3$.
In large divisible degree d, restriction of sections onto that
closure is surjective by Serre vanishing. The leading coefficient
of its Hilbert polynomial is the sixth intersection divided by $6!$.

Restrictions split as a direct sum over triples of extra exponents
because the extra variables are free. Over each such triple the
remaining base caps are the summed caps minus the linear costs
of that triple, independent of decomposition. Perturb by a small
ample base direction if necessary. The caps then vary in a compact
subset of the interior of the chamber. Subdivide the projection
into small rational boxes. On each box bound the base systems
coordinatewise from below and above by fixed rational ample caps approaching
one another with the mesh. Along common divisible degrees each
bound has leading dimension $d^3$ times its cubic intersection
on C divided by six, again by restriction and the Hilbert polynomial.
First take d to infinity, then the mesh to zero. The boundary has
measure zero. Both sums converge to the integral of the same
base cubic divided by six. Remove the perturbation by continuity.
This proves an identity for all positive rational multipliers,
so the mixed coefficient is exactly the projected one.

Use the chain of G, keeping the short tests for **all F**. Off the
two boundaries each active order is fixed. The marked witness's
own strict factor occurs among the tests even if it is outside G.
Thus the [fixed-scalar and persistence argument](mca-higher-variation.md)
uses that factor with coefficient degree below $150A<p$ and the
original nonjoint support. The short tests through six jets fit
since $7\cdot7635<k$. This is why shrinking the graph index is legitimate.

Consider a term $cJ$ of W with $J=X_1X_2X_3$ a product of nef classes.
Use the intersection rows $r_0=[-,b,J]$ and $r_i=[-,X_i^4]$ on the
primary fan. Put

    N₀ = b²J,    τ = (5,4,6,7,3,5),    η=(1/3,1/3,1,2/3,0,0),
    z = r₀·(P+τ)/N₀,    δ = r₀·η/N₀,    x = R b J/N₀ = U' b J/N₀.

Here x is a real intersection ratio. The primary fan is simplicial.
A polynomial with given upper grades has closure bounded by the
divisor with those coefficients on the upper rays and zero on lower
rays, by taking monomial orders along rays. In a product with four
pullbacks one can push the first slot down. For a Newton body with
zero lower minima it contributes its actual maxima. The cube gives
$\tau$. The rows are positive in all directions used by the replay.

Each $f_i$ spends at least $e_i\eta$ since an index $e_i$ monomial
requires at least $e_i/3$ positive letters. By additivity of maxima,

    x ≤ z−uδ,    fixed cycle · J ≤ N₀ (z−x−uδ/2).

For the second estimate cut by $D_0$ before G and by $f_i$ before S.
The second slots fit b and all other slots are nef. Compare after
each first cut on closures of affine components. Thus the estimate
requires no nefness of the vector of fixed maxima.

For $1\le r\le r_L$ put $a=120r/N_0$, $v_i=X_i^5/N_0$,
$c_i=r_i\cdot(P+\tau)/N_0$ and let $l_i,d_i$ be the smallest and
largest coordinate ratios of $r_i$ to $r_0$. Then

    x ≥ (a² v₁v₂v₃)^(1/10),
    R Xᵢ⁴/N₀ ≥ yᵢ(x) = max(lᵢ x, cᵢ+dᵢ(x−z), (a vᵢ⁴)^(1/5)),
    R² J/N₀ ≥ (a y₁(x)y₂(x)y₃(x))^(1/4).

Indeed Hodge gives $U'^2J/N_0\le x^2$, bounding $R^2J/N_0$ from
above as well. Use (3) and mixed Hodge on the five letters
$R,R,X_1,X_2,X_3$ for the first line. In the second, compare
the nonnegative vector of maxima of $U'$ and its nonnegative
difference from $P+\tau$ with the two rows, then use (3). For the
third line fix one R and use mixed Hodge in the remaining four slots.
The inequalities for nef classes follow from the pairwise mixed
inequality on ample approximations, valid over arbitrary fields
[by the algebraic intersection argument](https://arxiv.org/pdf/1304.1218).
After normalizing pure products to one, choose a minimizing tuple
with maximal sum of squared letter counts. If two letters differ,
both replacements by equal letters are still minima by the pairwise
inequality, contradicting maximality for one replacement. This proof
also works with one slot fixed.

Define $H_q(r,u)$ by summing over the five terms $cJ$ of W the quantity

    c N₀ (k+4)³/B · max_x [ z−x−uδ/2 + (x²−(a ∏ yᵢ(x))^(1/4))/g_q ].

Use the interval for x above. An empty interval rules out that rank.
An additional upper bound on rank follows by dividing by just the
selected fixed powers and counting columns,

    r ≤ (h+1) Σ_{i+2j+3ℓ ≤ 574−u} (1357−ceil(u/3)−i−j−ℓ).

## 5. Inverting the rank sum

Let $\theta=kn/A$, $C_1=2\theta+1$, $C_2=3\theta^2+C_1$. Write $P_i$
for [normalized volumes](mca-shared-price.md) §5. For the two boundaries,
the extra proper cut or algebraic scalar, and scalar ends, reserve

    E(h) = ceil(40h + 3 C₂ P₅(h+7635,1559,662)/5).

For the rank rows this is less than $B/500$. In fact G fits one
fifth of the enlarged three-cap embedding. Use its fifth power and
divide by five. The second equation and each additional cut fit
the full embedding, so [surface descent](mca-third-quotient.md) §4
gives the three indicated allowances. Algebraic-scalar components
use the third allowance by positive degree. Apply this bound once
in each contradiction, without adding it over levels.

If the clipped mass on G exceeds $\alpha B+E(h)$, (2) and
$\sum_i a_i\sum_z b_i(z)\le uB/45$ give

    L ≤ q(q+1)/g_q + (H_q(r,u)+u/45)/α.                                (4)

When the multiplier of $\lambda$ in (2) is nonpositive this follows
directly by nonnegativity of the cycles. Count the same pairs $(L,r)$
with $1\le r\le r_L$ by r first. At each r, minimize (4) over q from
0 to 11, then maximize over the feasible fixed indices u. The table
gives upper sums under the excess-mass hypothesis. In the final four
rows subtract $1/500$ from the target to obtain $\alpha$.

| Graph index | h | Target | Rank sum upper bound |
|---:|---:|---:|---:|
|86|51000|.920|2960457033111006|
|75|51000|.808|2843164757631179|
|44|51000|.665|2459619016812133|
|42|80000|28/45|4051375901436494|
|27|100000|21/45|5971992446145255|
|20|130000|18/45|8554480145301634|
|17|160000|17/45|10897668827674714|

Every upper sum times $\gamma$ is strictly below its net, contradicting
(1). The replay tests the smallest rank of each bin. For the maximum
over x round the lower endpoint and the affine and constant minorants
down, the upper endpoint up. On each piece the fourth root is concave
by geometric-mean concavity, so test endpoints and switches. Enclose
a switch in a dyadic interval of width $2^{-34}$ and take the positive
square at the right end and the increasing subtracted terms at the left.

Apply the first three rows to F of index 76–86, 45–75 and 0–44
respectively. For unused index $d=10,41,86$ respectively, let
$Y=(7635,203,d+2)$. The [lower-order count](mca-shared-price.md) §5
reserves

    ceil(1000·7635 + (4k³+2C₂) P₄(Y) + 6 C₂ prod(Y) + 2 C₁·7635·203).

In each case lower orders plus clipped mass cost less than $.926B$.
For empty F just use the lower-order bound. Let H be the product of
factors with $m_i>c_i$, of index s. Its clipped mass equals $sB/45$,
so $s\le41$. If $s\ge17$, the appropriate one of the last four rows
applied to H contradicts this mass. Thus $s\le16$. The complementary
shares equal their original values even on mixed points, and together
with lower orders cost less than $(.926-s/45)B$.

## 6. Extracting a regular product

If $s>0$, put $O=F/H$. Pay for $H\cdot\partial_3 H$ in full.
Away from that locus a mixed point on H and O has one simple H
factor and at least one order from O. Its original H share is at
most one half. Use $H\cdot O$ with coefficient one half, omitting
the pair when O is constant. Keep the full boundary allowances.
The sum of the first slots $\partial_3 H$ and $\frac12 O$ fits
$v=(7634,202,40+s/2)$ by additivity of maxima. Cut by these first,
then use H with $y=(7635,203,\max(10,s))$ for the graph cubic, or
$E=(7635,203,s+2)$ for the ordinary shifted Segre bound.

For general first slot v, height M, degree V and index e define

    y=(M,V,max(10,e)),   E=(M,V,e+2),
    price(v,M,V,e) = min((k+4)³ [v,y,W(y)], 4k³ [v,E,E,E,E]).

The two estimates use the same group chain and full F tests as
before, with the [ordinary graph bound](mca-shared-price.md) §5
allowing both shifts. For every $3\le s\le16$ the exact replay gives

    ceil(price(v,7635,203,s)) + ceil(100·7635 + 4 C₂ P₅(15270,406,174))
      < (.074+s/45−s/48) B.

Every remaining H incidence has $\partial_3 F\ne0$. Exactly one
factor of F vanishes, necessarily the original strict assignment.
Consequently a family exceeding B forces a nonempty product C of
factors in H each with more than $e_i B/48$ **regular strictly
assigned** labels. For $s=0$ the global bound already suffices.

### Compressing all the expensive factors together

Use the order-1000 auxiliary again. For lower bounds $(a,d,w)$ on
height, degree and index of C, let $N_j$ count columns at these caps
in the order $c+t,t,I,\ell,j'+2\ell,j'+\ell,2j'+3\ell,t+x$, where
$j'$ denotes the second jet exponent.

    h−ja, 1356−jd, 574−jw, 157−j, 315−2j, 259−j, 528−3j,
    1704−j max(d,2 ceil(w/3)).

Only for this upper bound on quotients relax the parity restriction.
The last entry uses a monomial attaining w or more. Negative caps
give zero. Test

    net > γ ((μ−1) N + Σ_{j≥1} N_j).                                  (5)

If every level $L\ge\mu$ had all members divisible by $C^{L-\mu+1}$,
(1) and additivity of maxima would contradict (5). Hence at some
such level a polynomial Q has maximal power $C^j$ with $j\le L-\mu$.
Then $U=Q/C^j$ misses at least one constituent f. On the regular
strict assignments to f the order of C is one, so U has order
at least $\mu$. This gives a proper pair $f,U$ and the auxiliary
caps still bound U.

For $\mu>1$ discard components with algebraic scalar or a generically
nonzero lower jet partial of U as before. On every other component
the local intersection length is at least $\mu$. The same surface
allowance at $h=160000$ is below $B/500$. For $\mu=1$ start directly
on the regular open of f, retaining every selected point. No lower
partial or multiplicity test is needed and the open graph count
includes constant scalar components. Thus no extra charge depending
on the large auxiliary height is needed in this case.

At current upper bounds $(M,V,w_{\max})$ for the product, each test
also verifies, for every $3\le e\le w_{\max}$,

    price((h,1356,574),M,V,e) < μ (e/48−1/500) B.

This contradicts the required load on the missed f, eliminating
the corner for the **whole** C. Start with $(7635,203,16)$. Apply
the following tests in order. The fifth row represents eight tests
at consecutive indices, using the listed degrees respectively.

| h | a | d | w | μ |
|---:|---:|---:|---:|---:|
|160000|71|71|3|4|
|160000|43|43|3|2|
|160000|4|4|12|1|
|31000|1500|1|3|1|
|1200000|d|36,34,33,30,28,24,20,19|3 through 10|1|
|3000000|4|4|11|1|
|3000000|13|13|10|1|

Height dominates degree, and degree dominates index divided by three.
The remaining C has height at most 1499 and the following degree limits.

| Index | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Degree | 35 | 33 | 32 | 29 | 27 | 23 | 19 | 12 |

Every constituent fits the same table since its degree row is
weakly larger. The [terminal lemma](mca-nested-discriminants.md)
excludes the claimed regular load for any one constituent. This
finishes the contradiction without summing prices for alternative
sections.

## 7. Verification boundary

Run the [rank replay](../../../scripts/probes/probe_mca_clipped_rank.py)
with Python 3.12 and assertions enabled. It computes the two moment
vectors, mixed products, rank sums, singular bills and fourteen
compression tests. The largest ratio of a compression price to its
strict allowance rounds up to 888,059 millionths. The separate
[terminal replay](../../../scripts/probes/probe_mca_nested_discriminants.py)
checks the remaining regular factors.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaClippedMass.lean)
checks the finite accounting with independently clipped shares,
the fixed contribution, the half-share bound, the index reduction
and the implication from the seven rows, singular charges and terminal
bounds. [Weight](../../../ArkLib/Research/ProximityGap/Frontier/McaWeightDegree.lean)
and [grade](../../../ArkLib/Research/ProximityGap/Frontier/McaSupportMax.lean)
additivity and the [full Taylor order](../../../ArkLib/Research/ProximityGap/Frontier/McaJetContact.lean)
are also formalized. The interpolation ranks, geometry and passage
from MCA to these hypotheses remain written.
