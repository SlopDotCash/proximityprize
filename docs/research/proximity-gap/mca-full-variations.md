# Taylor order in the scalar and all four jets

At length $n=2^{30}$ and dimension $k=2^{29}$ this written argument gives
MCA safety through **344,781,824 errors** at tolerance $2^{-128}$.
It applies to every injective grid over a prime field of size at least
the BLS12-381 scalar prime, and to every positive finite width. The lower
bound on the first failure improves by **212,631** over the
[moving primary calculation](mca-moving-primary.md).

## Why vary the scalar?

When the primary interpolation system has a fixed factor, even a very
large family of auxiliary equations might contain it too. Division
makes a proper intersection possible, but can destroy interpolation
at singular points. There is a way to pay for division in advance.
Recover an extra Taylor order for each division, then put back a
partial derivative for each discarded factor. Even if a factor
vanishes to order 100, its partial still vanishes to order at least 99.

The [fixed-scalar argument](mca-higher-variation.md) studies four
directions to control the rank of the witness equations. For the
intersection length we need five. At each marked hit, the scalar can
move if we compensate by changing the constant term of the message.
The slope of this correction depends on the hit. Its effect on the
highest term is nevertheless the same at every hit. This is the step
that allows us to spend multiplicity on a component of the intersection
before choosing a derivative graph.

## 1. Assignment with the original multiplicities

Set $D=k-1$, $A=728960000$, $\gamma=A-D=192089089$. Keep one witness
for each bad label, its entire nonjoint support and a set of A marked
agreements within it. Use [scalar projection](mca-third-quotient.md)
simultaneously on all these witnesses. In width b, failure to preserve
one nonjoint support restricts the projection vector to a proper
subspace. The at most p such subspaces contain at most
$p(p^{b-1}-1)<p^b-1$ nonzero vectors altogether.

Use $K=\mathbb F_p(X)$ with X the site variable, Z the scalar and
$Y_0,\ldots,Y_3$ the divided jets. The line at a site y is $L_y$.
With $T=X-y$ the free chart is

    Y₀ − L_y(Z) = T v − T² w + T³ z − T⁴ E₀,    (Y₁,Y₂,Y₃) = (v,w,z).

Write $\nu_y$ for T-order here and $\Delta$ for degree with weights
one on X, zero on Z and D on each jet. For exponents $(c,s,i,j,\ell)$
of the scalar and jets put $x=i+j+\ell$, $t=s+x$, $I=i+2j+3\ell$.
Use the six upper bounds

    (c+t, t, I, t+x, j+2ℓ, 2j+3ℓ) ≤ (6469,146,62,184,34,57).

In the primary interpolation also require $\ell\le17$, $j+\ell\le28$
and $x\le2\lfloor(184-t)/2\rfloor$. The [mixed lifts](mca-derivative-products.md)
§1 with $H=6469$ and primary order 108 give the following population,
sum of t and local rank bound.

    N = 5644504914,   J = 485533136238,   R = 171093405470
    108 A N − D J − n R = 14191307969902.

Thus there is a nonzero primary of weight below $108A$ with every
chart order at least 108. Factor over K and take primitive polynomial
representatives. For each witness choose a factor f with
$\sum_{\rm marks}\nu_y(f)>\Delta(f)$. Indeed the orders and weights
add with multiplicity, and the content in X cannot be strict. Then
$f(z,JP_z)=0$ identically by degree. Make this assignment **before**
forgetting repeated factors. The distinct chosen factors together
still fit all six linear bounds and their third exponents sum to at
most 17. Scalar and lower-order factors are counted in §6.

## 2. From chart order to full Taylor order

For a witness $(z,P_z)$ suppose Q has chart order at least m at its
A marks and satisfies

    Δ(Q) < mA − (b−1)γ,    b ≥ 1.

Then Q has order at least b in the full maximal ideal of
$(z,JP_z)$ over K. Otherwise take its first nonzero homogeneous
Taylor layer of degree $r<b$ in the five displacements. Choose a term
with the largest number j of jet letters and break ties
lexicographically from the highest jet down. Its nonzero coefficient
$a(X)$ has degree at most $\Delta(Q)-jD$.

At a marked site substitute

    Z = z + ε ξ,     P = P_z + ε (L′_y ξ + T U)

with a formal parameter ε, an independent ξ and a generic cubic U.
The agreement at y persists. The backward Taylor identity lifts the
change to the chart over the polynomial ring, since the remainder
after order three is divisible by $T^4$. In particular the coefficient
of $\varepsilon^r$ is divisible by $T^m$. The divided jets $U_i$ of U
are independent coordinates by a triangular change with unit diagonal.
The jet displacements after taking out ε are

    L′_y ξ + T U₀,     U₀ + T U₁,     U₁ + T U₂,     U₂ + T U₃.

Taking the scalar summand lowers the jet count. Every other
off-diagonal choice lowers the lexicographic order. Consequently the
chosen coefficient in the new variables is exactly $T^j a(X)$ at
every site, regardless of the slope $L'_y$. Summing the resulting
root orders gives

    mA ≤ deg a + jA ≤ Δ(Q) + jγ < mA.

This also proves the assertion for a constant initial layer.

The [Lean coefficient calculation](../../../ArkLib/Research/ProximityGap/Frontier/McaTriangularLayer.lean)
uses a single weight instead of the two successive comparisons.
Give the displacements of Z and the four jets weights 0, 1, 2, 3, 4.
Every off-diagonal choice strictly decreases this weight. Keep the
direction variables independent when taking the highest coefficient
in a new weight parameter. Even if two terms tie, their direction
monomials are different, so either coefficient can be extracted.
The [chart identity](../../../ArkLib/Research/ProximityGap/Frontier/McaFreeChart.lean)
uses $E_0+\varepsilon U_3$ for the new error coordinate. Its
$T^4$ term cancels the excess from the last jet exactly.

## 3. A proper section even on intersecting factors

Let F be the squarefree product of any nonempty collection of pending
third-order factors. It may consist of just one factor. Take lower
bounds $(h,d,e)$ for its maxima of $(c+t,t,I)$. The maximum of
$t+x$ is at least $g=\max(d,2\lceil e/3\rceil)$, by considering a
term attaining the index. The third exponent reaches at least one.

Use auxiliary order $m=4000$ and bounds

    (c+t, t, I, ℓ, t+x) ≤ (a,V,W,L,F₀),
    V = floor((mA−1)/D) = 5431,   W = 2280,   L = 600,   F₀ = 6840.

Compute $N,J,R$ as in §1 with the [ordinary chart rank](mca-pooled-degrees.md)
§2 for these bounds. Let $N_i$ count monomials at

    a−ih, floor((mA−1−idD−(i−1)γ)/D), W−ie, L−i, F₀−ig.

A negative cap gives zero. The sufficient dimension test for recovered
order μ is

    mAN − DJ − nR > γ ((μ−1)N + Σ_{i≥1} N_i).                    (1)

Start with weight below $mA$ and order m everywhere. Reduce the
weight cutoff by $(\mu-1)\gamma$, at cost at most $(\mu-1)\gamma N$
coefficient dimensions. At stage i, each original polynomial in the
remaining space is $Q=F^iG$ with $\Delta(Q)<mA-(\mu-1+i)\gamma$.
Stop if some G is outside $(F)$. Otherwise divide again. The quotient
is integral by primitivity and Gauss's lemma. Before the ith tightening
after division the quotient fits the caps for $N_i$ by additivity,
including $\Delta(F)\ge dD$. Lower its cutoff by γ at cost at most
$\gamma N_i$, since each monomial loses at most γ possible powers of
X. This implements the same reduction on Q. By (1) a nonzero space
remains, and the decreasing third exponent forces a stop.

Use the section $U_*=(\partial_3 F)^iG$. The derivative lowers or
preserves all the linear grades, so $U_*$ fits the original auxiliary
caps. Every constituent depends on the third jet with degree below p.
Thus $\gcd(F,\partial_3 F)=1$, and the section cuts properly on at
least one constituent missed by G. At each assigned point on F, §2
gives Q order at least $\mu+i$. If F has order r, division loses ir
and restoration returns at least $i(r-1)$. This gives order at least
μ even at a singularity or on several constituents at once.


## 4. Charging the intersection

Take f to be one missed constituent. In $f=U_*=0$ over K consider
a reduced irreducible threefold C. Either some partial of $U_*$
of total order below μ in the **five** variables is generically
nonzero there, or all those partials vanish on C. In the first case
cut by one such partial. It contains all the assigned points on C by
§3 and fits the auxiliary bounds. Charge the resulting surfaces in
full.

In the second case the generic length of the intersection along C
is at least μ. To see this over the possibly imperfect field K,
choose three coordinates algebraically independent on C. Pass to
their rational function field. C gives a closed point of the
remaining plane and the pair stays proper by localization. By
affine Bézout the residue degree is at most $6469\cdot1200000<p$.
It is therefore separable. After a splitting extension the local
length at each point equals the original length, by tensoring a
composition series and localizing at that point. In local plane
coordinates u and v the section belongs to $(u,v)^\mu$, by the
partial vanishing and $\mu<p$. Modulo this power there are
$\mu(\mu+1)/2$ monomials, and the multiples of f span dimension at
most $(\mu-1)\mu/2$ since f has no constant term. At least μ
dimensions survive.

Apply this length estimate to the **first pair of cuts**. Adjoining
free coordinates preserves the lengths, and the subsequent degree
bounds intersect against nef classes. Thus the open part of the
second case costs at most $1/\mu$ of the corresponding intersection.
Pay in full for the two exceptional loci where the active separant
or a chosen generically nonzero jet partial of minimal order of f
vanishes. The differential chain is the one for f. The strict factor,
fixed-scalar rank and persistence arguments of
[higher variations](mca-higher-variation.md) §§1–2 still apply.
All derivations use the original field. The splitting extension above
only verifies a local length.

Write v for the actual grade maxima of f, b for their upper bounds
from the table below, $E=(b_1,b_2,b_3+2)$, $u=(a,V,W)$,
$\tau=kn/A$, $C_2=3\tau^2+2\tau+1$ and $C_1=4k^3+2C_2$.
Use normalized mixed products as in the
[derivative product calculation](mca-derivative-products.md) §§2–3,
truncating to three coordinates for ordinary products. The
[dimension-two descent](mca-third-quotient.md) §4 costs at most

    C₂ (2[v,u,E,E,E] + [v,u,u,E,E]).                            (2)

The first term covers both chain boundaries. The second uses the
auxiliary body twice to cover the extra proper partial on components
of the first kind. One may choose the partial separately on each
component because all use the same bounding body.

Add the following open charge to (2).

* Rows 1–4 use $(4k^3/\mu)[v,u,E,E,E]$ by the
  [ordinary graph](mca-shared-price.md) §§5–6. Its recurrence uses
  products of the single-step monomials.
* Rows 5–12 use the two extra products of partials on the enlarged
  graph. Put $U=(a,V,W,6840,1440,2280)$, since
  $2(j+2\ell)\le W+L$ and $2j+3\ell\le W$. Keep just the first
  three entries of each vector if b has three entries. For
  $t_3=(1,1,3,2,2,3)$, $\rho=(1,1,4,3,3,5)$ put
  $G=b+\rho-t_3$, $E'=G-t_3$, $L'=E'-t_3$, $G_0=b-t_3$.
  Multiply $(k+4)^3/\mu$ by the mixed product of v, U and this cubic
  from §3 of the derivative product calculation.

      (E′)³ + G₀ ((E′)² + (E′−ρ)(2E′+G)/4 + (E′−ρ)(L′−ρ)/6).

The short compatibility equations fit since $7b_1<k$, and
$k(b_1-1)\ge n-A+1$. The vertex comparisons use the closed
inequalities in that calculation. In six grades U itself has equality
between the third and last entries. For the first variation enlarge
U to $U+\epsilon U_0$ with $U_0$ strictly inside the same chamber,
for instance $(300,150,60,190,34,56)$. The positive sums used to
compute facet contributions are then interior. The bound extends to
$\epsilon=0$ by continuity of mixed volume. Only v is allowed to be
an arbitrary support direction.

## 5. Removing factors and handling the last two

The last column is the surplus in (1). A plus sign on b appends
$(184,34,57)$. The lower corner is for the entire product F, while
b applies to the constituent removed.

| Row | a | Lower corner | µ | b | Surplus |
|---:|---:|---|---:|---|---:|
| 1 | 80000 | 1000,1,3 | 13 | 6469,146,9 | 12645410276333598027524500 |
| 2 | 600000 | 1,28,3 | 6 | 999,146,9 | 11138178805341543203125737 |
| 3 | 600000 | 3,3,9 | 7 | 999,27,9 | 36337337165910078310929053 |
| 4 | 1200000 | 3,12,7 | 2 | 999,27,8 | 139687465506259114941559285 |
| 5 | 600000 | 4,4,10 | 14 | 6469,146,15 | 15077682826049407658943386 |
| 6 | 600000 | 6,6,16 | 35 | 6469,146,31 | 103241080591444892223312232 |
| 7 | 184000 | 4500,11,32 | 52 | 6469,146,53 | 6199550602332328569693567 |
| 8 | 200000 | 4500,18,54 | 56 | 6469,146,58+ | 8361637077265471136124333 |
| 9 | 208000 | 4500,20,59 | 57 | 6469,146,62+ | 4331477729702718554915632 |
| 10 | 200000 | 11,11,32 | 46 | 4500,146,53 | 33836632170520168510437808 |
| 11 | 200000 | 18,18,54 | 54 | 4500,146,58+ | 2442809869932720620959685 |
| 12 | 200000 | 20,20,59 | 54 | 4500,146,62+ | 52169609265025039633328255 |

First treat third-order factors of index at least ten individually.
Rows 5–6 cover indices 10–15 and 16–31. At most one index e is at
least 32. For it use rows 7–9 for indices 32–53, 54–58 and 59–62
when the height is at least 4500. Use rows 10–12 respectively at
smaller height. The remaining lower bounds follow from
$h\ge d\ge\lceil e/3\rceil$ for actual maxima.

On the pending third-order product use the first applicable rule,
remove one missed factor and start again.

1. Use row 1 if the total height is at least 1000.
2. Use row 2 if the total degree is at least 28.
3. Use row 3 if the total index is at least 9.
4. Use row 4 if the total index is at least 7 and degree at least 12.

This ordering enforces the upper bounds in the table. At termination
the product fits $T=(999,27,8)$. If its index reaches seven its degree
is at most eleven. Its intersection with its third partial covers
all assignments with vanishing product separant, including shared
zeros. Pay the ordinary price $C_1[T,T,E_T,E_T,E_T]$ once with
$E_T=(999,27,10)$. Each remaining assignment is regular and strict
on its own factor. There are at most two factors since each costs
at least three units of index.


### Signed comparison for the regular assignments

Use [the contact and minor arguments](mca-mixed-graph.md) §§4–6.
Here w and d are the factor's index and degree. A dash omits the
$t+x$ bound. The margin is the minimum floor of the surplus divided
by its positive slope in A.

| w | d | Test | m | a | V | W | L | F₀ | Comparisons | Margin |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1–13 | N | 4000 | 35000000 | 5440 | 2560 | 660 | 6840 | 3458 | 97145 |
| 3 | 14–27 | S | 4000 | 100000000 | 5440 | 3100 | 760 | — | 686 | 171628 |
| 4 | 2–15 | N | 4000 | 35000000 | 5440 | 2560 | 660 | 6840 | 10868 | 4282 |
| 4 | 16–27 | S | 4000 | 35000000 | 5440 | 2800 | 750 | — | 636 | 26406 |
| 5 | 2–15 | N | 4000 | 35000000 | 5440 | 2560 | 660 | 6840 | 15488 | 217777 |
| 5 | 16–27 | S | 3500 | 15000000 | 4760 | 2397 | 735 | — | 660 | 8664 |
| 6 | 2–15 | N | 1100 | 1500000 | 1496 | 616 | 158 | — | 7540 | 174795 |
| 6 | 16–27 | S | 2000 | 2700000 | 2720 | 1220 | 360 | — | 1368 | 401 |
| 7 | 3–11 | S | 2500 | 5000000 | 3400 | 1225 | 500 | — | 540 | 17573 |
| 8 | 3–11 | S | 2500 | 5000000 | 3400 | 1225 | 500 | — | 576 | 429636 |

For each row take $\ell=1,\ldots,\lfloor w/3\rfloor$. With a fourth
grade cap, run the actual maximum g from $\max(d,2\lceil w/3\rceil)$
to $d+w$. The inner space subtracts $(h,d,w,\ell,g)$ from the outer
caps. Additivity makes the space of multiples exactly f times this
inner space. For both ranks, translating the value jet by the line
preserves the caps in both directions. In fixed degree t the constraint
$x\le F_0-t$ factors off the common centered value-jet power
$(2t-F_0)_+$. Its chart order is that exponent and its initial form
is a nonzero divisor. Thus the ordinary exact block calculation
applies in the remaining degree, using $\min(s,F_0-t-x)$ in the gain
and leaving $q-s$ unchanged. This supplies equality on the subtracted
side as well as the outer one.

Let $N,K'$ be the two populations, $J,J'$ their moments, $R,R'$
their chart rank functions, and $M=N-K'$. Fix
$\theta=\lfloor K'/M\rfloor$ at height 999. For fixed site data all
moments, populations and ranks are affine in h, since even the inner
scalar cap reaches every jet degree. Test $h=d,999$ before taking
minima, including $0<\theta M\le K'$.

* For (S) put $z=\max(4,d)$,
  $B_0=m+\lfloor(\theta(735z+450)+500)/1000\rfloor$ and
  $q=B_0-\theta r$ for $0\le r\le d+w$. Use the weight bound $zD$.
  Indeed for a regular strict assignment the evaluated third partial
  has order at least $r-1$ and at least three at equality sites by
  the [third commutator](mca-third-quotient.md) §2. Its degree is
  at most $\Delta(f)-D$. Strictness forces at least $D+1$ equality
  sites, so $\Delta(f)\ge D+3(D+1)$. The test is

      M(B₀ A−θγ) + (K′−Mθ) zD − D(J−J′) − n(R(q)−R′(q−r)) > 0.

* For (N) use the coefficient of shortest length j at top index
  as in the contact argument, with selected degree λ. Its ordinate
  degree is at most $\min(d-j,g-2j)$ since each positive-jet letter
  costs two units of the fourth grade. This leaves
  $\min(d-j,g-2j)-\lambda$ for nonlinear groups. Omit the second
  bound when uncapped. Skip negative room. The largest required group
  has degree at most 13. Use the same clipped packets, whole edges
  and discriminant credits as in §§4–6 of the minor argument.
  For $w=3$ set $B_0-m=\theta\lambda$ if $\lambda<5$ except at
  $(d,\lambda)=(11,4)$. In the remaining $w=3$ cases use
  $\lfloor4\theta\lambda/5\rfloor$. For $w\ge4$ use
  $\lfloor3\theta\lambda/4\rfloor$. For $0\le b\le\lambda$ set

      q = B₀−θb,   v = q−b−round(735(d−λ)/1000),   s = R′(v+1)−R′(v).

  Here $0<v\le q$ and $0<s<K'$. With packet cost $C_y$ and loss x,
  the complementary minor and the convex lower bound on the subtracted
  rank require

      M B₀ A + (K′−Mθ) Dλ − D(J−J′)
          − n(R(q)−R′(v)−(q−v−b)s) + K′ C_y − ns x > 0.

For pricing take the largest d in each row. At $w\le5$ clear the
regular linear graph by the Lth power of the separant. The section
is nonzero by nondivisibility. Its caps are
$(a+998L,V+(d-1)L,W+(w-3)L)$. Use the four-dimensional directional
derivative of [§7](mca-mixed-graph.md) at $(998,d-1,w-2)$ for
$w=3,4$ and $(1996,2d-2,5)$ for $w=5$. For $w\ge6$ use
$C_1[b,u,E,E,E]$ with $b=(999,d,w)$ and $E=(999,d,w+2)$.
Include $2(2k-1)\cdot27\cdot999$ for omitted locator labels in
each Newton row.

## 6. Adding the charges

Reserve $1000H$ for scalar ends. These are shared within each primary
chain. The pure scalar product, the three lower orders, at most 17
third-order factors, the frozen product and at most two final chains
fit this allowance. For orders zero through two use the rows
$(2\tau+1)\nabla P_2/2$, $C_2\nabla P_3/3$ and $C_1\nabla P_4/4$
at $(H,146,64)$ from [the earlier count](mca-derivative-products.md)
§5, with index price zero at order zero. Combine these with rows
1–6 of §5 by coordinatewise maximum r.

Let p be the price vector from the applicable row 7–12 and e its
actual index, or use zero for both when absent. Fill missing entries
with zero. By additivity on disjoint factors the charge before frozen
and final sections is at most

    ceil(1000H + H max(r₁,p₁) + 146 max(r₂,p₂) + e p₃
         + (62−e)r₃ + 184 p₄ + 34 p₅ + 57 p₆).

Pay the full frozen charge in every case. Then allow any zero, one
or two final sections with total index at most $\min(8,62-e)$,
even allowing repetitions and ignoring other conflicts.

| e | Allocations | Largest charge including final sections |
|---|---:|---:|
| 0 | 25 | 117113916388827340589499044281282809030 |
| 32–53 | 1100 | 142828425421729208164861337175229273590 |
| 54–58 | 132 | 153558060003172734384251955267316487408 |
| 59–62 | 12 | 153557502005997860279806029245682691316 |

The maximum occurs at index 54 with an index-eight survivor. It is
below the smallest field budget by 537127618785922044570199259585037077.
Thus at A agreements the number of bad labels times $2^{128}$ is
below the field size. Keeping full supports also covers every smaller
error radius.

## Verification and limits

Run the [exact calculation](../../../scripts/probes/probe_mca_full_variations.py)
with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_full_variations.py
```

There are 41,820 endpoint comparisons. The script checks two failures
with fixed parameters. The primary surplus becomes negative 24
agreements below A. The most restrictive signed margin becomes
negative 402 agreements below A. Neither gives a failure witness.

Lean proves [full Taylor order and restoration at a polynomial message](../../../ArkLib/Research/ProximityGap/Frontier/McaJetContact.lean)
in `order_at_message` and `restore_at_message`. The hypotheses are
the degree and weight bounds, marked hits and free-chart divisibility.
The proofs include the [coefficient weight estimate](../../../ArkLib/Research/ProximityGap/Frontier/McaTaylorWeight.lean)
and [restoration at singular points](../../../ArkLib/Research/ProximityGap/Frontier/McaTaylorRestoration.lean).
Lean also checks the
[dimensions and budget](../../../ArkLib/Research/ProximityGap/Frontier/McaFullVariationBudget.lean)
with each price rounded up separately. The latter uses the slightly
larger cap $153558061\cdot10^{30}$. The chart ranks, geometric
estimates, coverage by the indicated cases and application to the
prize remain written arguments.
