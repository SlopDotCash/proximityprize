# Counting fixed orders with polar intersections

At half rate take $n=2^{30}$, $k=n/2$, $D=k-1$, $A=727890000$,
$\gamma=A-D$ and

    B = 154095187621958656428822154526901524485.

This is the floor of the BLS scalar prime divided by $2^{128}$.
For any prime at least that large, any injective grid of length n
and any positive interleaving width, the written argument below and
the [regular factor bound](mca-two-mark-bounds.md) give MCA safety
at tolerance $2^{-128}$ through **345,851,824 errors**. The first
failure is therefore at least **345,851,825**. The gain over the
[shared intersection estimate](mca-clipped-rank.md) is 230,000.

## Why count a polar?

When every auxiliary equation has the same factor, vanishing of
order L at a witness can come from that factor, from the remaining
equations or from both. A high order s of one fixed factor g is
expensive. Its intersection with a nonzero jet derivative has
multiplicity at least $s(s-1)$. This second factorial moment bounds
the mean order, even for a divisor which was never assigned a
witness in the primary interpolation.

There is a defect at $s=1$. For a small g, intersect it with the
primary if they have no common factor. If g divides the primary,
intersect it with the primary separant on the nonregular locus,
including simple ramification. Only the regular assignments to
small factors now need individual limits. We can check these limits
after one further argument forces every expensive factor into a
single small product. The same retained witnesses are used for
the fixed orders and the residual square at each level. This is
the point where the two moment estimates can be added.

## 1. Interpolation and rank

Use [the two interpolation spaces](mca-clipped-rank.md#1-two-interpolation-spaces)
with unchanged shapes except for primary scalar-plus-jet cap
$H=14084$ and the new A. Keep one witness per bad scalar, its full
nonjoint support and A marks. Use the same simultaneous projection
over the original field. Work over $K=\overline{\mathbb F}_p(X)$,
with scalar Z and four jet variables. The three ordinary maxima are
height (scalar plus jet degree), jet degree and derivative index,
with weights $0,1,2,3$ on successive jets for the last maximum.
They add under multiplication.

At multiplicities 150 and 1000 use the mixed lifts and the two
moment rows from the linked proof. For population N, jet-degree
moment J and local rank bound R take

    net = m A N − D J − n R.

For the auxiliary, $1000A-1356D<0$. The actual column length is the
positive part of $mA-Dt$. Using the signed count still gives a lower
bound on dimension. The primary net is 124,731,516,690,510. Choose
a nonzero primary member. Use its primitive representatives and the
strict assignment before removing repeated factors, as in the linked
proof. Let F be the product of distinct assigned third-order factors
and $S=\partial_3 F$. Call a third-order assignment regular if S is
nonzero at the witness. Then just its assigned factor vanishes in F,
and this factor has nonzero last partial.

For auxiliary height h let $V_L$ be the K-span at weight strictly below
$1000A-(L-1)\gamma$, with the same interpolation conditions, and
$r_L=\dim_K V_L$. Use the [rank bands](../../../ArkLib/Research/ProximityGap/Frontier/McaRankBands.lean)
and [Taylor variation](mca-full-variations.md) to get

    net ≤ γ Σ_{L≥1} r_L,        ord_P V_L ≥ L

at each witness P, with fixed scalar and displacements in the jets.
Indeed independent highest coefficient vectors remain independent
over K by clearing a relation and taking its highest degree. Each
band has at most $\gamma$ weights. A first nonzero variation of
order $u<L$ of an interpolant would give a coefficient below
$(1000-u)A$ in degree with order at least $1000-u$ at each mark.
The resulting vanishing passes to the K-span. Site conditions
themselves need only hold before taking that span.

## 2. One set of witnesses for every factor at a level

Use a row of the table in §4. Put $b=(H,203,w)$ and write brackets
for mixed degrees, with diagonal

    P(a,d,e) = e³ (360d(2a−d)−330ae+85e²)/216,    a≥d≥e≥0.
    V = P(b),     ρ(Y) = [Y,b,b,b,b]/V = (a₁,a₂,a₃) · Y.

The three coefficients are the gradient at b divided by $5V$, all
positive. A single slot occupied by a polynomial uses its actual
maxima. For two slots occupied by the same polynomial we use its
generated Newton class. Translate by generic constants **after**
forming incidence and differential tests, transporting the tests
as well. This preserves the maxima and orders. It makes the finite
list of needed supports downward closed, since the coefficient under
a given higher monomial contributes a distinct power of the translating
vector and all degrees are below p. For a space use a spanning set.
Thus the affine chart survives on the common toric refinement and a
jet derivative fits the translated Newton body of the polynomial.
See [the translation and moving square](mca-clipped-rank.md#3-the-residual-intersection).

Skip the third-order count if F is empty. At a nonzero level write
the gcd of $V_L$ as $\prod_g g^{m_g}$, with part $D_0$ prime to F.
A general member Q after division avoids every factor of F, by gcd
one and infinitude of K. The pair

    F,  S D₀ Q

is proper since F is squarefree and every factor depends on the last
jet with degree below p. Discard pure scalar gcd zeros by degree.
Off the pair a single simple factor of F supplies at least L orders.
On the pair use its reduced threefolds. Each component with scalar
algebraic over K contributes at most one label from K-points. For a
varying scalar, if a jet partial of order below L of a level member
is generically nonzero, its proper section contains all witnesses
on that component. Discard these cases.

On a remaining threefold the system has local order at least L.
Complete Z to a transcendence basis by two jets. In the remaining
plane the residue degree is at most $H(h+H)<p$ by the pair degree,
so the generic point splits separably. Plane Taylor expansion detects
local order, and jet derivatives lower it by at most their order.
Hence the generic fixed-scalar jet order and local order agree.
The ambient local ring is a regular local surface. A proper pair
of orders a and d has length at least ad there. Modulo the
$(a+d)$th power of the maximal ideal, its multiples span at most
$d(d+1)/2+a(a+1)/2$ dimensions out of $(a+d)(a+d+1)/2$.

Discard three further proper boundaries on each component.

1. Take the product of one least-order generically nonzero jet
   partial of each factor of F and each distinct jet-dependent
   gcd factor, including order zero for an absent factor.
2. Use the active separant of the F chain and one for the chain of
   each jet-dependent gcd factor hitting the component. Pass to a
   lower jet when required. An identically vanishing terminal scalar
   puts us in the algebraic-scalar case.
3. Remove the zeros of S if S does not vanish generically. Thus a
   retained nonregular witness lies on a generically nonregular
   component, including the simple ramification case.

Put $\theta=kn/A$, $C_1=2\theta+1$, $C_2=3\theta^2+C_1$ and
$Y=(h+H,1559,662)$. The pair fits $Y/5,Y$ in each row, and the
boundary products fit Y by additivity. The two derivative shifts
for [surface descent](mca-higher-variation.md) fit Y as well.
The first two discarded cases are disjoint and share one allowance.
Each of the four allowances uses the pair degree once, followed by a
possibly component-dependent cut and two surface directions. Use
divisible multiples for rational caps. Including scalar ends and
scalar gcd factors the entire cost at one level is at most

    E_h = ceil(100h + 4 C₂ P(Y)/5).

Assign a witness on several surviving components once before counting
any orders. Write $s_g$ for the fixed orders there and t for the
minimum generic residual order. The boundary tests fix all $s_g$.
Use the pointwise orders and $t=0$ off the pair. In either case

    L ≤ Σ_g m_g s_g + t.

The discarded sets can vary with L. We will charge $E_h$ only once
by assuming a large mass and choosing a surviving sample separately
at each level.

## 3. The two graphs and the fixed orders

For each retained threefold Z' two counting estimates will be useful.
First the [graph cubic](mca-derivative-products.md#3-projecting-the-mixed-volume)
on the primary gives at most

    κ(k+4)³ b³[Z′],     κ = 35/12 + 1/(4w).

Indeed the five products have coefficients $1,1,1/2,1/4,1/6$.
Every direction fits b except $b+(0,0,1)$, used once in the term
of coefficient $1/4$, which fits $(1+1/w)b$. Compare by effective
boundary differences on the closure of the affine component,
with the other classes nef. The cubic applies to an arbitrary
retained threefold by [restriction to the cylinder](mca-clipped-rank.md#4-from-degrees-to-a-rank-bound).

Second, for a jet-dependent g hitting the component with maxima
$(h_g,d_g,e_g)$ put

    E_g = (max(h_g,e_g+3), max(d_g,e_g+3), e_g+3).

The count using g is at most $4 k^3 E_g^3[Z']$. Here we use the
[ordinary graph estimate](mca-third-quotient.md) with all original
jets retained. The additional next derivative has one linear
graph equation on the active open. Its bidegree at most $(1,1)$
gives the factor four for dimension three. The numerator recurrence
has bidegrees bounded by $(i,i+1)$ through $i=k-1$. The two index
shifts fit, with the extra padding keeping the jet segments even
at index zero. Include compatibility of every higher original jet
with the recovered one, also when the active order drops. Use the
lower jet partials of all hitting F factors and the short iterates
in the [fixed-scalar and persistence argument](mca-higher-variation.md).
These use jets through six and cost at most seven per primary
letter after clearing denominators, with $7H<k$. The original
strict assignment supplies the radical and persistence test on
either graph. A varying-scalar persistent curve costs at most
$n-A+1\le k$ labels, paid by its scalar degree. This application
does not require strictness of an incidental g or invariance of
the intersection under differentiation.

Let $y=\rho(g)$ denote the functional on its actual maxima. Write

    p₀ = a₃+(a₁+a₂)/3,
    e(y) = y + 2(a₁+a₂)y/(3p₀) + 3(a₁+a₂+a₃),
    β = κ(k+4)³ V/(αB),       T = 4k³ V/(αB).

Since $h_g\ge d_g\ge e_g/3$, we get $e_g\le y/p_0$,
$\rho(E_g)\le e(y)$ and $y\ge a_1+a_2\ge1/1000$ for each
jet-dependent g.

For each f in F with $y<u$ retain regular assignments up to mass

    M_f = αB (λ y − T e(y)⁴).

Allow a fractional last label. Retain every other assignment to F,
including all nonregular ones. This rule is independent of L.
Suppose their retained mass exceeds $\alpha B+E_h$. After discards
at a nonzero level, take any mass $\alpha B$ and normalize to a
probability distribution. We claim that every jet-dependent gcd
factor satisfies

    𝔼[s_g] ≤ λ y.                                                     (1)

For $y<u$ intersect g with F if g is outside F. If g belongs to F,
use its proper intersection with S on the nonregular part. The
third boundary of §2 ensures that S vanishes on the entire relevant
component in this case. The length is at least $s_g$. The second
slot fits b, the first fits $E_g$. By the g graph and mixed
log concavity the cost divided by $\alpha B$ is at most

    4 k³ [b,E_g,E_g,E_g,E_g]/(αB) ≤ T ρ(E_g)⁴ ≤ T e(y)⁴.

The only remaining contribution for a factor in F has order one
and mass at most $M_g$. This proves (1) for small y.

In general take any nonzero jet partial of g of order one. Its
intersection with g is proper by irreducibility and degree, and
pays at least $s_g(s_g-1)$. The g graph costs at most $4k^3 E_g^5$.
On the primary graph use the translated Newton class $U_g$ for
both slots. Mixed Hodge gives $U_g^2 b^3\le V y^2$. Off the pair
in §2 the factorial contribution vanishes. Therefore

    𝔼[s_g(s_g−1)] ≤ min(T e(y)⁵, β y²).

Variance gives $\mathbb E[s_g]^2-\mathbb E[s_g]$ as a lower bound.
For $u\le y\le v$ check $\lambda^2 y-\lambda\ge T e(y)^5/y$ at
both endpoints, then use convexity of the right side. For $y\ge v$
use $(\lambda^2-\beta)v\ge\lambda$ and $\lambda^2>\beta$. These tests
ensure $\lambda y\ge1$ and give (1). The small-branch checks at
$1/1000$ and u give, by convexity throughout that interval,

    λ y − T e(y)⁴ ≥ y/(45 p₀ α),
    λ y > (1+R) T e(y)⁴,       R = max(125000/H,1356/203,574/w).

In particular $M_f\ge e_f B/45$.

## 4. Rank remaining after the fixed orders

On the normalized graph of the residual system write U for its
translated Newton class, M for the moving class and J for the unit
five-cube. Put $R_0=M+J$ and

    x = R₀ b⁴/V,      z = ρ(h+5,1360,580).

The cube maxima are $(5,4,6)$. Pushforward and additivity give
$\sum_g m_g\rho(g)\le z-x$. The residual system has gcd one and
no boundary divisor is fixed since some section attains each
supporting value. By the [moving square and leading boxes](mca-clipped-rank.md#3-the-residual-intersection),
the difference $(U+J)^2-R_0^2$ after pushforward pays at least $t^2$
on every residual base threefold, and $R_0^5\ge120 r_L$. In
particular the cube terms cancel from the difference. The
[mixed degree inequalities](https://arxiv.org/pdf/1304.1218)
give

    (U+J)² b³/V ≤ x²,       R₀² b³/V ≥ (120 r_L x³/V)^(1/4).

For the second inequality hold one $R_0$ fixed in the four-slot
mixed inequality. Apply the primary graph estimate to the difference
to bound $\mathbb E[t^2]$. Now take expectations in the last inequality
of §2, using (1) for every fixed factor and Cauchy for t. This gives

    L ≤ λ(z−x) + sqrt(β (x² − (120 r_L x³/V)^(1/4))).

Since $0<x\le z$ and $\sqrt\beta<\lambda$, we have $L<\lambda z$.
For $q=\max(0,\lambda-(\lambda z-L)/x)$ we obtain

    q ≤ sqrt(β),       r_L ≤ min(N,V x⁵(1−q²/β)⁴/120).

One algebraic inequality handles both branches. Put
$P(v)=3v^2-8\lambda v+5\beta$, let c be its smaller root, and put

    C = λz−L,    X = min(z,C/(λ−c)),    p = min(L/z,c).

Since $0<c<\lambda$ and $5(\beta-c^2)=8c(\lambda-c)$,
we have $p^2<\beta$. Also $Xp=\lambda X-C$, and either
$X=z$ with $P(p)\ge0$ or $P(p)=0$. Set
$a=x(\beta-p^2)$, $b=x(\beta-q^2)$ and $d=X(\beta-p^2)$.
These are nonnegative, and $xq\ge\lambda x-C$ implies

    a + 4b − 5d = (x−X)P(p) − 4x(q−p)² − 8p(xq−λx+C) ≤ 0.

Weighted AM–GM gives $ab^4\le d^5$. Cancel $\beta-p^2$ and
multiply by $V/(120\beta^4)$ to get the claimed uniform bound
by substituting $(X,p)$ for $(x,q)$. Equality in the maximization
holds at $x=X$, including when $L=0$.
The [rank replay](../../../scripts/probes/probe_mca_polar_orders.py)
encloses the root with rational bounds, rounding x up and q down.

| Index of F | w | Spare index | h | α | λ | u | v | Upper sum of ranks | Total ppm |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|76–86|86|10|87000|.975|4.8|.214|.715|4994137453826657|985746|
|61–75|75|25|90000|.930|4.3|.240|.730|4839458524030204|977755|
|46–60|60|40|110000|.870|4.0|.256|.750|5761937449888982|979571|
|0–45|45|86|120000|.570|3.68|.278|.770|7249559530081109|985891|

Multiplying each rank sum by $\gamma$ gives strictly less than net,
a contradiction. The retained third-order mass is at most
$\alpha B+E_h$. For the other assignments use the
[lower-order product bound](mca-clipped-rank.md#5-inverting-the-rank-sum)
with r equal to the spare index plus two,

    P₄ = 3r² (H(406−r)−203²) + 7r⁴/8,
    ceil(1000H + (4k³+2C₂)P₄ + 6C₂ H·203r + 2C₁ H·203).

The last column includes this amount, $E_h$ and $\lceil\alpha B\rceil$,
in millionths of B rounded up. In particular a failure requires at
least one regular cap to have been exceeded.

## 5. Simultaneous divisibility

Let C be the product of the small f exceeding their individual
regular limits before clipping. Suppose C is nonempty. For **every**
$1356\le h\le125000$ and every nonzero level, $C^L$ divides its gcd.
Indeed if the exponent of f were below L, every regular assignment
to f would lie on the proper pair $f,D_0Q$, since the other F
factors and the last partial of f are units there. Use the f graph
on this regular open, with the strict f itself providing the short
tests. No boundary discard is needed. The cost is at most

    4 k³ [E_f,E_f,E_f,E_f,(h,1356,574)] ≤ αB R T e(y)⁴ < M_f.

The first inequality compares the last slot with $R b$ and uses
log concavity. The strict inequality is the second small-branch
test. This contradicts the definition of C. Since the factors are
distinct we have forced all their powers together.

If the maxima of C are at least $(H_0,d_0,w_0)$, then $r_L=0$ as
soon as L exceeds any of $h/H_0,1356/d_0,574/w_0,157$. The last
bound holds since C has a positive third exponent. Otherwise set

    a = h+5−L H₀,     b′ = min(a,1360−L d₀),     c′ = min(580−L w₀,3b′).

After division, disjoint unit cubes at the leading exponents of a
basis fit these caps by additivity of the maxima and index at most
three times jet degree. Enlarge the height and degree if necessary
to stay in the ordinary chamber. Thus

    r_L ≤ min(N, floor(P(max(a,c′),max(b′,c′),c′)/120)).

At auxiliary height 125000, the lower corner $(5,5,14)$ makes
$\gamma\sum r_L$ strictly smaller than net. This excludes index
at least 14. At each index e in the table, run the same test
at height 125000 with the next higher degree as both degree and
height lower bounds. At auxiliary height 24000 use the next higher
height and degree $\lceil e/3\rceil$. The smallest of the 23 strict
surpluses is 136,189,760,475,547,803,190.

| Index of C |3|4|5|6|7|8|9|10|11|12|13|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum degree |49|47|44|41|38|35|31|27|22|16|8|
| Maximum height |1640|1601|1561|1521|1462|1422|1382|1323|1263|1203|1144|

The rows decrease, so each individual f in C inherits the degree
bound at its own index and has height at most 1640. The
[two-mark comparison](mca-two-mark-bounds.md) puts its regular
load strictly below $e_f B/45\le M_f$, a contradiction. Thus
the retained count is the whole count and is less than B.

## Verification boundary

Run the [polar replay](../../../scripts/probes/probe_mca_polar_orders.py)
with Python 3.12 and assertions enabled. It recomputes the mixed
moments, four rank sums and all 23 common-power exclusions.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPolarMoments.lean)
proves the weighted first moment and rank implication from the
order estimates, the fixed and moving degree budgets and the
threshold inequalities. The [maximum and rank sum](../../../ArkLib/Research/ProximityGap/Frontier/McaPolarMaximum.lean)
include the algebraic inequality above, the integer square-root
enclosure and passage to integer rank caps. Numerical inputs to
those caps remain external. The intersection bounds, the graph argument
and the full MCA assembly still use written proofs.
