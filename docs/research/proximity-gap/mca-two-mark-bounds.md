# Two bounds on marked orders and one quartic mean

Use the [polar order reduction](mca-polar-orders.md) at $A=727890000$.
Here $D=2^{29}-1$, $n=2^{30}$, $k=D+1$ and $\gamma=A-D$.
For each assigned irreducible third-order f of height $h\le1640$,
index w and jet degree d as below, **fewer than $wB/45$ labels**
can be strictly assigned to f and regular on the full assigned
third-order product. This is the terminal estimate needed in §5
of the reduction.

| w |3|4|5|6|7|8|9|10|11|12|13|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum d |49|47|44|41|38|35|31|27|22|16|8|

## 1. What can vary over the grid?

A site has two useful orders. The first comes from the whole
factor f and the second from a divisor of a top coefficient of f.
The first controls contact directly. The second is often much
cheaper to sum on marked sites. We can shift the interpolation
order by a combination of both, as long as each sum is paid from
the correct degree. A separate observation helps with one quartic.
When all four roots approach the center, their mean approaches it
to **integral** order even when no individual root has integral
order. Evaluation at the mean can improve the discriminant bound
for a cluster with more than one slope.

Use the notation and [signed determinant](mca-nested-discriminants.md#2-a-determinant-on-the-quotient)
of the earlier terminal estimate. Write $\delta=\Delta(f)$ and
$g_y$ for its free order. At a regular assignment the last partial
is nonzero on the witness. The [commutator and separant bound](mca-third-quotient.md)
and inverse chart give

    δ ≥ max(d,4)D,      δ < Σ_marks g_y ≤ δ+γ,      0 ≤ g_y ≤ d+w.

Let $\ell$ be the greatest third exponent, $t_0$ the maximum jet
degree plus positive-jet count and j the shortest positive-jet
length at index w. Use the [coefficient factorization](mca-nested-discriminants.md#3-a-degree-credit-averaged-over-the-grid)
of a chosen length-j coefficient,

    H₀ = C₀ Q ∏ P_m^m.

Here $C_0$ is site content, Q contains all linear ordinate factors
and copies beyond j, and each $P_m$ is a squarefree product of
nonlinear factors. For $\lambda=\deg_{Y_0}Q$ and $v_m=\deg_{Y_0}P_m$,

    Σ m v_m ≤ min(d−j,t₀−2j)−λ.

By the [locator estimate](mca-mixed-graph.md) using full nonjoint
supports, discard at most $2(2k-1)\cdot1640\max(d,16)$ labels on
which Q vanishes identically. Pay this amount even on direct rows.
For the ordinary centered order $a_y$ of Q the remaining witnesses
give

    0 ≤ a_y ≤ λ,      Σ_marks a_y ≤ Δ(Q),      Δ(Q) ≥ Dλ.

## 2. A single signed comparison

Choose global caps $(H,V,W,L,F_4)$ for scalar plus jet degree, jet
degree, index, third exponent and jet degree plus positive-jet count.
Zero in the last entry omits that cap. Subtract $(h,d,w,\ell,t_0)$
in active coordinates for the inner space. Take the populations
$N,K$, degree moments $J,J'$ and free chart ranks $R,R'$ of the
two spaces as in the [rank formula](mca-nested-discriminants.md#2-a-determinant-on-the-quotient).
Set $M=N-K$ and fix $\theta=\lfloor K/M\rfloor$ at height 1640.

Unless a section not divisible by f already vanishes on all the
retained witnesses, there are M independent rows. The signed minor
has degree at most $D(J-J')-K\delta$. With $m_y$ chosen rows marked
at y it has order at least

    m_y q − R(q) + R′(q−g_y).

Take the root packets, layers, credits $C_y$ and contact cap x from
[nested discriminants](mca-nested-discriminants.md) §§3–4. The two
coefficient bases are checked by exact elimination for $w\le9$.
For the higher indices only the direct comparison is needed.
For any global choice of separate or nested groups and weights
$0\le 2\alpha_v(v-1)\le n$, the degree and contact estimates give

    average C_y ≤ δ−Δ(Q),      g_y ≤ a_y+x.

For fixed integers $0\le\eta\le\theta$ and b put
$q=b-(\theta-\eta)a_y-\eta g_y$. Summing the two marked estimates
over the M rows gives at least $M(bA-(\theta-\eta)\Delta(Q)-
\eta(\delta+\gamma))$ for the marked term. The remaining degree is

    (K−ηM)(δ−Δ(Q)) + (K−θM)Δ(Q).

Both coefficients are nonnegative. It suffices at every site to have

    M(bA−ηγ) + (K−θM)Dλ − D(J−J′)
          + (K−ηM) C_y − n(R(q)−R′(q−g_y)) > 0.                    (H)

Averaging and summing the marked term now exceeds the degree of
the minor. [Lean checks this implication](../../../ArkLib/Research/ProximityGap/Frontier/McaTwoMarkBounds.lean)
using finite mark sets. A [degree cutoff proof](mca-signed-dimension.md)
now takes the same inequalities directly to a section outside the
multiples, given the evaluation and shifted chart conditions. The
scale, grouping, weights and intercept
are fixed before considering individual sites. Hold all local data
fixed when comparing $h=d$ and $h=1640$. Both scalar caps reach the
jet caps. Thus $M$, $K-\theta M$ and the left side of (H) are affine
in h, which justifies testing only these endpoints.

There are three forms of the finite test.

* The direct comparison (S) of the earlier note uses $q=b-\theta g_y$
  and $\delta\ge\max(d,4)D$ without Q. Test every $0\le g_y\le d+w$,
  including when the final cap is active.
* Default Newton rows take $\eta=0$ in (H), with the intercept and
  supporting line of [the earlier comparison](mca-nested-discriminants.md#4-contact-using-whole-newton-edges).
  Use $v=q-a_y-\lfloor(735(d-\lambda)+500)/1000\rfloor$ and
  $\sigma=R'(v+1)-R'(v)$. Replace the inner rank by the lower
  bound $R'(v)+(q-v-a_y-x)\sigma$. The tests include $0<\sigma<K$.
* The custom rows evaluate both ranks directly. They check every
  $0\le a_y\le\lambda$ and every $0\le g_y\le d+w$. Weights are
  in millionths of D per copy or layer, except for the quartic below.
  For each option $(x,C)$ at content order $0\le c\le j$ use
  $C+n\max(0,g_y-a_y-x)$ and minimize over these options. Indeed at
  $c\ge j$ all coefficient offsets saturate, so each additional
  unit of content increases x by one and credit by n. The extension
  charges no more than the actual credit. For the supporting line
  each such unit gives a net gain of $n(K-\sigma)$.

## 3. The quartic comparison

Take $(w,d,\ell,t_0,j,\lambda)=(5,16,1,19,3,1)$ and a sole group
$P=P_3$ of degree four. Over the rational function field in Z write
$P=\sum p_iY_0^i$ and $\Delta(P)=4D+E$. Its mean root is
$\mu=-p_3/(4p_4)$. Define

    W = (4p₄)⁴ P(μ)/p₄
      = −3p₃⁴ + 16p₄p₂p₃² − 64p₄²p₁p₃ + 256p₄³p₀.

Since $\deg_X p_i\le(4-i)D+E$, W is a polynomial of degree at
most $4D+4E$. It is nonzero because a rational root would have
been placed in Q.

Take U equal to the sum of the four clipped orders when all four
are positive, and zero otherwise. In the positive case the centered
mean has positive order by the sum of the centered roots. It is a
rational function over the coefficients, so its order is at least
one, with infinite order allowed. Each difference between the mean
and a root has order at least that root's clipped order. The split
expression for W is $(4p_4)^4$ times the product of these differences.
Thus $\operatorname{ord}_y W\ge U$, even without assuming that
$p_4$ is a unit. In the other case use polynomiality.

Consequently the mean over the grid of $4D+\lfloor D(U-2)/2\rfloor$
is at most $4D+E$ by $2D\le n$. Use the floor of four fifths of the
ordinary quartic discriminant credit plus one fifth of this mean
credit, for each of the three copies. At the pattern
$(1/2,1/2,1,1)$ the pair sum is seven and U is three. Thus the
increment above $4D$ changes from $\lfloor D/3\rfloor$ in the
first test to $\lfloor D/2\rfloor$ in the second. The same mixture
must also be used at sites where it loses.

At caps $(291330836,10940,5615,1539,13995)$, $b=8408$ and $\eta=0$,
the normalized margin changes from $-398477$ using the discriminant
alone to $632602$ with the mixture. The replay checks both signs while
keeping the exact inner rank and all other parameters fixed.
Lean checks the
[cleared polynomial and global credit](../../../ArkLib/Research/ProximityGap/Frontier/McaQuarticMean.lean)
and [both local orders on a split chart](../../../ArkLib/Research/ProximityGap/Frontier/McaMeanOrder.lean).
The [quartic grid theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaSiteCredit.lean)
combines these bounds on a squarefree quartic without a rational
root over the function field. It constructs the charts and uses
one valuation at each site for both scores.

## 4. A smaller regular graph for last exponent one or two

Every retained label now lies on f and a section not divisible by
f, with three ordinary caps $U=(H,V,W)$ for the section. The pair
is proper. Use the [regular prices](mca-nested-discriminants.md#5-bounding-the-labels)
with height 1640 replacing 1499. On the free graph use degree
$\max(d,6)$. For the five-term cubic at $w\ge6$ use
$c=\max(w,10)$ and $y=(1640,\max(d,c+2),c)$. The coefficients
and directions are those of the [projected cubic](mca-derivative-products.md#3-projecting-the-mixed-volume).
Include the locator cost of §1. There are 324 choices for which
the replay uses a cheaper estimate, all with $w\ge5$, $\ell\le2$.

For those choices use ordinary jets, a constant rescaling. Define

    y=(1640,max(d,w+2),w),     u=(1,1,3),      σ=(0,0,1),
    ρ=u+σ,       G=y+σ,        O=y−u,         E=G−u.

On the open $S=f_3\ne0$, with subscripts denoting partial
derivatives, put

    D₀ = ∂X + Y₁∂₀ + Y₂∂₁ + Y₃∂₂,    N = D₀ f,    R = −N/S,
    F₂ = f₃₃,     B₁ = R F₂,    J₀ = D₀² f,    J₁ = 2 D₀ S + f₂.

Here R is the fourth derivative. The rational derivation
$\delta_0=D_0+R\partial_3$ preserves f. Set $V_0=S\delta_0$.
Differentiate $SR=-N$, using $\partial_3 N=D_0 S+f_2$. Since
$\partial_3 F_2=0$, the following identities hold on the graph.

    V₀ P = S D₀ P − N∂₃ P      for base polynomials P,
    V₀ R = −J₀ − R J₁ − R B₁,
    V₀ B₁ = −F₂ J₀ − B₁ J₁ − B₁² − N D₀ F₂,
    δ₀ S = D₀ S + B₁.

These calculations take place before restriction to the auxiliary
section. Give R weight $\rho$ and $B_1$ weight E, keeping them as
formal variables in the representatives. For $\ell=1$ omit $B_1$
since $F_2=0$. The four identities show that $V_0$ raises weights
by at most E and preserves degree at most one in R. Indeed $S,N$
fit $O,G$, the two J terms fit $E+\rho,E$ respectively and the
$B_1$ derivative fits $2E$ without R. The recurrence

    M₀=R,       M_{i+1}=V₀ M_i−i(δ₀ S) M_i

represents derivative $4+i$ as $M_i/S^i$. It keeps $M_i$ affine
in R with weight at most $\rho+iE$. Clear R **once after iteration**.
For $M_i=P_i+R Q_i$ the numerator $S P_i-N Q_i$ fits $G+iE$
because $O+\rho=G$. Through order $k+3$ this fits $(k+4)E$.
For $\ell=2$ retain just the extra equation $S B_1+N F_2=0$ of
weight $O+E$, linear in $B_1$ with invertible leading coefficient
on the open.

The two mixed prices, before rounding and adding the locator cost,
are respectively

    (k+4)³ [U,y,E,E,E],          (k+4)³ [U,y,O+E,E,E].

The brackets polarize the quintic P of the polar reduction.
For the second price let X' denote the sum of the first two base
directions with independent coefficients, s the graph dilation and
t the terminal dilation. At exponent q of $B_1$ the residual base
caps are $X'+sO+(s+t-q)E$ for $0\le q\le s+t$. The base bodies
add in their common chamber. Integrate P of these caps divided by
120 in q. Differentiate once in each base coefficient and once in
s at zero. The moving upper endpoint has no t dependence there.
The integral contributes $[U,y,O+E,E,E]t^3/6$, giving the stated
price after three t derivatives.

Use the regular open throughout. It is étale locally parametrized
by the scalar and the first three jets. By the [terminal tests and
persistence](mca-higher-variation.md), the tests of orders k through
$k+2$ have fixed-scalar rank three at the retained witnesses. A common
curve surviving also order $k+3$ is persistent by the strict
commutator argument. A varying-scalar persistent curve costs at most
$n-A+1$, covered by the remaining terminal scalar segment since
$(k+4)1639>n-A$. A constant scalar costs at most one label per
component. Thus cutting properly or spending a remaining degree
on a persistent component gives the same upper bound. These tests
use the original strict factor on its regular open.

## 5. Exhaustion and reproducibility

Run the [terminal replay](../../../scripts/probes/probe_mca_two_mark_bounds.py)
with Python 3.12 and assertions enabled. It generates the case tree
independently of the stored test choices. At fixed index w the
ranges are

    ceil(w/3) ≤ d ≤ table(w),      1 ≤ ℓ ≤ floor(w/3),    2d+ℓ ≥ w,
    max(d,2 ceil(w/3)) ≤ t₀ ≤ d+w,
    ceil(w/3) ≤ j ≤ min(w,d),      2j+ℓ ≥ w.

If $3\ell=w$, a monomial attaining $\ell$ has no other positive
letters, so $j=\ell$. For each possible $\lambda$ take all partitions
permitted by §1. A certificate may finish an entire triple or a
fixed $t_0$ by the direct comparison. Otherwise it covers all
partitions at fixed $(t_0,j,\lambda)$ together, grouped by total
degree, or individually. A zero code descends one level. The
nonzero codes select a profile and test parameters. The replay
recomputes the ranks, local recoveries and mixed prices and requires
strict inequalities before rounding diagnostics.

| w | Triples | Records | Partition instances | Tests | Minimum margin |
|---:|---:|---:|---:|---:|---:|
|3|49|630|2663|9294|2582|
|4|46|2083|13210|21534|11|
|5|43|4978|29440|45374|154|
|6|79|9695|56253|83516|36|
|7|72|20118|129191|156152|24|
|8|65|17084|125492|139352|66|
|9|85|9204|79403|100978|300|
|10|71|81|0|4486|2188|
|11|55|55|0|2786|132905|
|12|48|48|0|2254|393696|
|13|14|14|0|580|654797|

All 627 triples, 63,990 records and 566,306 comparisons pass.
There are 2,947 nested choices, 49 custom weight tuples including
12 with positive $\eta$, and one mean test. Of the smaller graph
counts, 244 use $\ell=1$ and 80 use $\ell=2$. Each integer price
after rounding and adding the locator cost satisfies $45\,\mathrm{price}<wB$.
Margins are floors of the tested surpluses divided by $M(b-\eta)$
or by $M(b-\theta)$ for direct rows. They quantify only the local
comparisons. The finite replay and the cited Lean results leave
the global geometry and the end-to-end MCA statement as written
arguments.
