# Ordinary orders and weighted coefficients in the eighth-rate Taylor calculation

At **321,850,000 agreements** the written MCA bound covers **751,891,824 errors**,
so the first failure is at least **751,891,825**. This adds 27,181 errors to the
Taylor-dual result. The exact first failure remains open.

## Setting and inherited arguments

Take n = 2³⁰, D = 2²⁷−1 and the budget B = 154095187621958656428822154526901524485.
For the MCA safety problem at tolerance 2⁻¹²⁸ use the assumptions of [the
Taylor-dual calculation](mca-taylor-dual.md), namely arbitrary positive finite
width and any injective grid over a prime field at least as large as the BLS12-381
scalar field. If there are B+1 bad labels, select one witness for each and use the
single simultaneous scalar projection from that proof. Retain every original
nonjoint support and mark A of the hits for each witness. The proofs below use only
marks of the witness in question or orders on the full grid. The same projection
and the same support for each chosen label are used in each comparison.

Use the retained cascade with the projected first round, strict assignment of
regular factors, the Taylor direct estimates and the signed minor at multiplicity
one. Only the source parameters and the following tests on actual singleton factors
change. In particular the test does not change the criteria for regular assignment,
the geometric proper-section prices or the persistence argument.

## Local orders at derivative index six

Write T = X−x and center Y at the received affine line Lₓ(Z). For the factor f use
the free chart

    fbar(T,v,u,w,e) = f(T,Tv−T²u+T³w−T⁴e,v,u,w),
    g = ord_T fbar.

Suppress Z and the translations of X,Y in the notation. The weighted index of v,u,w
is 1,2,3. If the exponent of w reaches two, P = [w²]f is nonzero and depends on
X,Z,Y only. For exponent one and actual maximum j+2ℓ = 3, with j,ℓ the exponents of
u,w, at least one of Q = [vuw]f, R = [u³]f or C = [uw]f is nonzero. Prefer Q, then
R, then C.

Use C only when Q=R=0 identically. The ordinary order of C in T,Y is at least
φ₅(g), by [the two-root proof](two-root-budget.md). For P it is at least φ₆(g),
where

    φᵣ(g) = max(0,g−2,min(r,g−1)).

Indeed the identity for P is

    T²[w²]fbar + T[we]fbar + [e²]fbar = T²P(T,Tv).

At fixed v and u=0, expand the coefficients of w and 1 in f at Y=Tv. Their first
and second Hasse coefficients respectively cancel in this combination. This proves
the loss-two bound for every g. For g=2,…,7 the replay expresses each forbidden
coordinate [TᵃYˢw²]f with a+s<g−1 by the zero chart rows below Tᵍ. The homogeneous
block of degree s+2 contains all possible cancellations, counting e as degree one.
The 56 identities have common denominator 60. For C the 35 identities have
denominator 6.

For nonzero G chosen as Q or R, give T,Y weights 2,1 and write ν for the resulting
order. Then ν(G)≥g at every contact. To see this, translate v,u,w by T³r,T²s,Tt
respectively and e by r−s+t in fbar. This keeps Y unchanged. Extract the
coefficient of rst for Q or s³ for R. The derivative index bound rules out higher
contributing monomials. Setting u=w=e=0 leaves T⁶G(T,Tv). Thus each nonzero TᵃYˢ in
G has a+s≥g−6. For a≥6 this suffices. For a=0,…,5 and s=0,…,10 the checker gives
132 additional chart identities at cutoff 2a+s+1 with common denominator 6, proving
2a+s≥g. Only factors of actual jet degree d≤13 enter this alternative, so s≤d−3≤10.
Each homogeneous chart certificate is an exact linear combination over the
rationals. All denominators divide 60 and hence are units throughout the stated
prime range.

## Ordinary signed tests

Let δ be the weighted degree of the factor in X and all jets with weights 1,D. Let
N,J be the outer source population and jet-degree moment, with primes after
subtracting the actual factor caps. Set B₀=N−N′ and let λ(q,g) denote the rank
difference R(q)−R′(q−g) with only the jet-degree caps omitted. Use η=A−D for b=5
and η=min(A−D,(δ−4D)/3) for b=4.

For a witness off the chosen P or C, its coefficient evaluation is nonzero of
degree at most δ−2D. On the witness's own marks, summing φ gives at most δ−2D. The
separant gives the simultaneous inequality ∑g≤δ+η. Hence for i>j≥0 set

    q(g) = max(0,m+bi−j−(i−j)g−jφ(g)),
    M = (m+bi−j)A−(i−j)(δ+η)−j(δ−2D).

Every marked sum of q is at least M. As in [the signed minor
calculation](mca-signed-minor.md), the absence of a proper cut on this off-family
implies

    ∑ₓ [ B₀ M + N′δ − D(J−J′) − n λ(q(gₓ),gₓ) ] ≤ 0.             (1)

The checker obtains a positive summand for every g, contradicting (1). In the
indicated chamber, the unnormalized comparison is affine separately in height and
in δ on both sides of the bend D+3A. It suffices to test the endpoints and the bend
when present. The last cutoff is zero on the linear tail and stays zero. Every case
uses its original factor interval, narrowed to the heights where the direct
estimate needs help.

## The weighted coefficient and its full-grid bounds

For Q or R use j=0 and the separate slope in the verifier. Let δ₀ be the lower
endpoint for b=5 or D+3A for b=4. Set E=max(0,δ−δ₀) and S=m+(b−1)i. Define μ(g) by
taking the integer floor of the summand in (1) at δ₀ divided by S B₀, minimized
over the height endpoints. The replay checks N′≥iB₀ and, for b=4, 3N′≤4iB₀. The
latter makes the left slope nonpositive. Thus if the proper cut fails,

    ∑ₓ μ(gₓ) ≤ −β E,       β = min_height n(N′−iB₀)/(S B₀).          (2)

The ratios at intermediate heights are bounded by the endpoint extrema because both
numerator and positive denominator interpolate affinely.

Factor the nonzero G in the polynomial ring in X,Z,Y as V times the product of Hₑᵉ,
grouping the positive-Y-degree irreducibles by multiplicity e. Write dₑ=deg_Y Hₑ,
uₑ=Δ(Hₑ)−dₑD, v=ordₓ V, and sₑ=ν(Hₑ). Primitivity over the scalar function field,
degree additivity and the local result give

    0≤sₑ≤dₑ,    g≤2v+∑ₑ e sₑ,
    ∑ₓ vₓ + ∑ₑ e uₑ ≤ δ₀−(3+∑ₑ e dₑ)D + E.                         (3)

In a nonempty off-family every witness evaluates nontrivially on every Hₑ. Use the
following bounds, each summed over the entire grid.

| Local quantity | Upper bound on its sum | Condition |
|---|---|---|
| sₑ | n−A+D+uₑ | dₑ=1 |
| sₑ | c₀+(13/5)uₑ | dₑ=1 and the off-family exceeds the interpolation price below |
| 1 when sₑ>0 | n−A+2D+uₑ | dₑ=2 |
| sₑ(sₑ−1) | 2dₑ(dₑ−1)D+4(dₑ−1)uₑ | dₑ≥2 |
| 2⌈sₑs_f/2⌉ | 2(dₑd_fD+d_fuₑ+dₑu_f) | e≠f |

The first and third rows count evaluation roots on any one witness's marks,
allowing all n−A unmarked sites. For the last two rows use the discriminant and
resultant bounds of [the joint contact proof](joint-contact-budget.md) with T=τ².
The order in τ of the original resultant is even, so the lower bound sₑs_f rounds
up to the next even integer. The groups are squarefree and pairwise coprime over
the scalar function field since the actual Y degrees are smaller than the
characteristic. Factoring before label specialization avoids denominators.

### A core bound that uses every site

For a linear Hₑ call the c sites with sₑ=1 its core. An off-witness marks at most
D+uₑ core sites. Impose multiplicity r=10000 there and R=40000 elsewhere on a
common equation of total (Z,Y)-degree at most H=10¹⁰ and Y-degree at most l=65000.
Its strict (X,Y) weighted cutoff is T₀=RA−(R−r)(D+uₑ). Use

    L = ∑_{j=0}^l (H+1−j),    K = ∑_{j=0}^l j(H+1−j),
    R_s = (H+1)s(s+1)/2.

The dimension is at least LT₀−DK, since negative widths can be discarded. The
imposed conditions cost at most c R_r+(n−c)R_R, expanding at T,Y−Lₓ(Z). A strict
surplus would give a nonzero equation vanishing identically after every off-witness
specialization, by at least T₀ roots with multiplicities. [Algebraic section
descent](algebraic-section-descent.md) bounds such an off-family by

    H((4D+2)l−2D)+l(n−A+1).

Consequently an off-family larger than this price satisfies

    c ≤ c₀ + (R−r)L uₑ/(R_R−R_r),
    c₀ = n−[L(RA−(R−r)D)−DK−nR_r]/(R_R−R_r).

The displayed slope is at most 13/5. The condition is simultaneous for all linear
factors. If one violation occurs, a single equation already counts the entire
off-family.

### Exact price check

For each partition of every degree from 0 to d−3, the [price
table](../../../scripts/probes/eighth_ordinary_prices.py) supplies nonnegative
integer prices for vertical order and the table quantities, plus a common number
Λ≤β. The checker requires the vertical price to be at most Λ and each combined
coefficient of uₑ in the priced upper bounds to be at most eΛ. By (3), for total
local price p the resulting sum is bounded by

    ∑ₓ pₓ ≤ base + Λ E,

where base includes the constant parts of the priced table and Λ times δ₀−(3+∑ e
dₑ)D. For every local state the checker verifies

    min_{0≤g≤2v+∑ e sₑ} μ(g) + p > base/n.

Once 2v reaches the constant tail of μ, increasing v cannot lower the left side.
These inequalities contradict (2). Prices depend on the fixed factor partition,
never on a witness.

### Population accounting

For each fixed factor, split the family once into those on and off its chosen
coefficient. The on-family costs at most 558((4D+2)11−2D)+11(n−A+1), by algebraic
section descent. The degree guard follows from δ≤15D, coefficient X degree at most
13D and Y degree at most 11. For the off-family take the larger of the common
interpolation bound and the existing proper-section price. The latter dominates in
each case. Add the on-family charge to that price. Exclusive degrees or coefficient
choices for one fixed factor do not require separate simultaneous charges.

## Parameters and complete replay

Use A=321850000. Keep the [Taylor-dual source caps](mca-taylor-dual.md) for the
singleton signed rows, the index-seven handoff at 9D and both J7 and K7 through jet
degree eight. Move the E1 split to 12D, including the common endpoint in both
comparisons. Set the E1 upper and lower slopes to 16000 and 42000 respectively, and
the slope of E2c to 44000. Keep Q1 at 1773. The predecessor's degree-nine
comparison at the old split is no longer required. As in that proof, choose the
smaller of the retained and Taylor direct prices whenever both apply.

For every uniform source recompute V=⌊(mA−1)/D⌋. Keep the previous corners and use
the following parameters. In particular the Short order and three index caps
triple.

| Source | m | H | V | W | L | U |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 66 | 3845 | 158 | 64 | 16 | 32 |
| Early height | 121 | 4900 | 290 | 119 | 29 | 60 |
| Early degree and index | 121 | 5618 | 290 | 119 | 29 | 60 |
| Middle | 1200 | 42750 | 2877 | 1200 | 300 | 630 |
| Peel | 2200 | 471400 | 5275 | 2112 | 528 | 1118 |
| Tall linear | 12000 | 250000000 | 28775 | 11490 | 2959 | 6000 |
| Tall quadratic | 12000 | 20000000 | 28775 | 11490 | 2959 | 6213 |
| Tall five | 12000 | 100000000 | 28775 | 11490 | 2959 | 5900 |
| Short | 18000 | 364500 | 43163 | 18180 | 4545 | 9429 |

The following bounds use the listed minimum heights through 560. For the ordinary
margin divide the summand of (1) by S B₀ and round down. For the weighted margin
use the minimum local sum minus base/n and round down. A dash means that no
weighted coefficient is needed. For E6 the weighted case begins at degree three.

| Signed row | Jet degrees | Minimum height | Ordinary i | Ordinary j | Weighted i | Ordinary margin | Weighted margin |
|---|---:|---:|---:|---:|---:|---:|---:|
| E2d | 10 | 249 | 42590 | 8600 | 30000 | 632433 | 2311253 |
| E3 | 11 | 220 | 41569 | 5890 | 30000 | 486909 | 1439145 |
| E3twelve | 12 | 220 | 40131 | 2500 | 34000 | 272258 | 405843 |
| E3x | 13 | 190 | 39850 | 2300 | 32000 | 246448 | 466468 |
| E6 | 2–7 | 423 | 16440 | 1998 | 16440 | 477593 | 555342 |
| Q1 | 2–9 | 150 | 1773 | 201 | — | 466336 | — |
| Q2 | 10 | 128 | 1803 | 555 | — | 1282705 | — |
| Q2high | 11–12 | 115 | 1720 | 200 | — | 452963 | — |

The verifier checks each certificate against the entire required height interval at
its actual jet degree. It then runs the original signed comparisons, requiring a
certificate wherever one fails. It also verifies that the fee of the underlying row
is the same as that used for the alternative, adding the on-coefficient charge
where necessary. All other signed rows, including E3x at degree 14, use the
pointwise method.

Run the [verifier](../../../scripts/probes/probe_mca_eighth_ordinary.py) in a fresh
process with assertions enabled for the inherited Taylor checks.

    python3 -B scripts/probes/probe_mca_eighth_ordinary.py

The [section tests](../../../scripts/probes/eighth_ordinary_sections.py) reuse the
retained cascade profile in that process. Only standard-library Python and the
predecessor scripts are required. The finite checks comprise 21 degree-specific
coefficient alternatives, 4,304 additional rank comparisons, 374 multiplicity
partitions and 56,377 local states. The complete replay gives 16 uniform cuts and
16,424 signed or coefficient comparisons. The cover of 183,828 singleton shapes has
102,470 direct cases and 81,358 by intervals. It also pays for the empty case and
pairs. The maximum bill occurs at the direct shape (96,29,6,1,3) in the order
height, jet degree, derivative index, last exponent and combined maximum.

    Unreserved prefix     9448791749382011128496858530785687363
    Additional pair cost 126874437900016307300944448469058662912
    Largest total        154084262922173682537885175569727136422
    Budget               154095187621958656428822154526901524485
    Spare                    10924699784973890936978957174388063

The upper count contradicts the selected B+1 labels. Monotonicity applies through
the stated error count. This is a written argument with exact arithmetic checks.
The inherited geometric arguments and operational assembly have not been verified
end to end in Lean.
