# Using the full derivative index and the specialized multiplicity

At length 2³⁰ and rate one eighth, **321,600,000 agreements** suffice to
guarantee MCA safety through **752,141,824 errors**. This raises the lower
bound on first failure to **752,141,825**, a gain of 100,000.

Set A=321600000, k=2²⁷, D=k−1. Assume a prime field of size at least the
BLS12-381 scalar prime, an arbitrary injective grid and any positive finite
width. The tolerance is 2⁻¹²⁸. Use the count budget and scalar reduction of
[the ordinary-order calculation](mca-eighth-ordinary.md) followed by
[the split uniform cuts](mca-eighth-split.md). Every witness retains its full
original nonjoint support and its own A marked hits. A single contact bound
covers the entire degree-14 index-six linear case, even if the last ordinary
coefficient C is nonzero.

## The six possible highest-index coefficients

Let f have actual derivative index six and degree one in the last jet. Center Y at the received affine line at a site, write T=X−x, and suppress the scalar variable Z. As before let g be the order in T after substituting

    Y=Tv−T²u+T³w−T⁴e.

From this ordered list choose the **first nonzero polynomial** G=[vⁱuʲwˡ]f. The order is fixed for the factor, before selecting a site or label. Since i+2j+3ℓ=6 and ℓ≤1, the list is exhaustive.

| Monomial | Number r of jets | Loss L | Shared residual degree cap b |
|---|---:|---:|---:|
| vuw | 3 | 0 | 11 |
| u³ | 3 | 0 | 11 |
| v²u² | 4 | 1 | 10 |
| v³w | 4 | 1 | 10 |
| v⁴u | 5 | 1 | 10 |
| v⁶ | 6 | 2 | 8 |

Write ν for order with weights (2,1) on T,Y, and ρ for the multiplicity in Y after setting T=0, taking it infinite for the zero polynomial. The key local inequalities are

    ν(G) ≥ g−L,          ρ(G) ≥ g.                              (1)

Here is a finite proof independent of the Y degree. To force the vanishing of [TᵃYˢ]G take the homogeneous block of degree t=s+r in Y,v,u,w and rescale to

    F=T⁶ f(T,Y,v/T,u/T²,w/T³).

The coefficient of Tᵃ is a linear combination of Y^(t−i−j−ℓ)vⁱuʲwˡ for 6−a≤i+2j+3ℓ≤6, ℓ≤1. Write its coefficients as cᵢⱼₗ, with absent terms zero. Delete the earlier, identically zero monomials from the table. The desired coefficient is the cᵢⱼₗ of the selected monomial.

After Y=v−u+w−e, the scaled expression equals T⁶ times the old chart at v/T,u/T²,w/T³,e/T⁴. An output vᴵuᴶwᴷeᵐ in the Tᵃ coefficient comes from an original T exponent

    a+I+2J+3K+4m−6 = a+s+r−6+J+2K+3m.

Suppose g>2a+s+L. All output coefficients with J+2K+3m≤6−r+a+L vanish. Set v=1, which preserves this conclusion by homogeneity. Put B=1−u+w−e and x=u/B, y=w/B, z=e/B. Since 1/B=1+x−y+z, the substitution and its inverse multiply the coordinates by units, preserving the filtration of weights (1,2,3). After dividing by Bᵗ we find that the terms through weight 6−r+a+L vanish in

    ∑ cᵢⱼₗ xʲyˡ(1+x−y+z)ⁱ.

The replay writes each target coefficient as an exact linear combination of those zero rows. At a=0 it uses the stronger limit 6−r, sufficient under g>s, proving the second inequality in (1). For a≥6 the allowed monomial set has stabilized, so it suffices to use the a=6 calculation. All 42 identities have denominators dividing six, invertible throughout the stated fields.

### A sharper bound for each T degree

The [integral calculation](mca-eighth-integral-rows.md) extends to the last
four coefficients. In fact, a surviving TᵃYˢ term of G implies

    g ≤ a+s+min(r,a+Lₐ).

Use the following Lₐ and set Lₐ=0 for a≥6. To verify the formula, check
the same coefficient identities through weight 6−r+min(r,a+Lₐ).
At a≥6 both the threshold and the allowed inputs have stabilized.

| G | a=0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| vuw or u³ |0|0|0|0|0|0|
| v²u² or v³w |0|1|1|0|0|0|
| v⁴u |0|1|1|1|0|0|
| v⁶ |0|2|2|2|1|0|

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaEighthIntegralRows.lean)
checks these forms by kernel reduction, then proves the order implication
from normalized vanishing for arbitrary a and s. Only the two v⁴u rows at
a=1,2 use doubling. All other forms recover the coefficient directly over
any commutative ring. In characteristic two, take coefficient one on the
following inputs (i,j,ℓ), written as three digits, and zero elsewhere.

    a=1   011 120 310 410
    a=2   011 101 120 201 210 400 410 600

In both examples 410 occurs once. Every observed output through weight
a+2 is even, as checked by `binary_obstruction`. This limits recovery from
the indicated rows alone. It makes no claim about the prize in small
characteristic.

## Two extra units of discriminant

On the actual degree-14 row write E=δ−14D≥0, where δ is the weighted degree of f in X and the jets with weights 1,D. Since r jets have been removed, deg_Y G≤14−r≤b and Δ(G)≤bD+E. Factor before label specialization as

    G=V(X,Z) ∏ₑ Hₑ(X,Z,Y)ᵉ,

grouping positive-Y-degree irreducibles by multiplicity. Let dₑ=deg_Y Hₑ and uₑ=Δ(Hₑ)−dₑD. At a site let v₀=ordₓV, sₑ=ν(Hₑ), rₑ=ρ(Hₑ). Primitivity over the scalar function field gives 0≤sₑ≤rₑ≤dₑ. Put t₀=2v₀+∑ e sₑ. We have

    g ≤ t₀+L,       ∑ₓ v₀+∑ₑ e uₑ ≤ (b−∑ₑ e dₑ)D+E.               (2)

If v₀=0, then ρ(G)=∑ e rₑ. Let S be the groups for which rₑ>sₑ. Such groups necessarily satisfy 2≤sₑ<dₑ, since a term of weighted order zero or one cannot contain T. Hence (1) also gives

    g ≤ t₀ + min(L, ∑_{e∈S} e(dₑ−sₑ)).                       (3)

Every group in S contributes at least sₑ(sₑ−1)+2 to the order of its discriminant in τ after substituting T=τ². The usual lower bound is sₑ(sₑ−1). To prove the improvement, work over the τ-adic field with scalar function field coefficients. By a constant projective change fixing the center, make the leading coefficient a unit. This is possible since the specialized polynomial is nonzero and the scalar function field is infinite. Local multiplicities are unchanged. The discriminant of the homogeneous binary form changes by a unit, as follows by factoring into linear forms and applying the determinant to each pair.

Let aᵢ be the valuations of the roots in an algebraic closure, with multiplicities. These are nonnegative, allowing infinity for a zero root. Write xᵢ=min(1,aᵢ). Substituting Y=τU and using additivity of the minimum coefficient valuation in products gives ∑ xᵢ=sₑ. The number of positive aᵢ is rₑ. If rₑ>sₑ some xᵢ is strictly between zero and one. Thus the discriminant order satisfies

    ord_τ disc ≥ 2∑_{i<j} min(aᵢ,aⱼ)
               ≥ 2∑_{i<j} xᵢxⱼ
               = sₑ²−∑ xᵢ² > sₑ(sₑ−1).

The original discriminant is a polynomial in T, so this order in τ is even. Its baseline sₑ(sₑ−1) is also even. This proves the gain of two. The degree allowance for the full sum remains 2dₑ(dₑ−1)D+4(dₑ−1)uₑ. All other group, pair and linear core allowances are unchanged.

## Simultaneous pricing of the loss and the discriminant

Use the weighted comparison of the ordinary-order calculation at lower endpoint 14D, slope i=34000 and j=0. The heights tested are 185 and 560. In the notation of that proof, failure of a proper cut on the off-G family would give

    ∑ₓ μ(gₓ) ≤ −β E.

The verifier considers every partition of every degree from zero through b. The first price in each row is a common bound Λ≤β and the second is the vertical price, at most Λ. The remaining prices apply to the same moments as in the ordinary-order calculation. The constant part of their upper bounds, plus Λ(b−∑ e dₑ)D, is called base. Their combined coefficient of each uₑ is bounded by eΛ. By (2), the sum of the resulting local prices is at most base+ΛE.

At v₀=0 enumerate every subset S of the eligible groups, using the upper limit (3) on g and adding twice each selected discriminant price. At v₀>0 simply allow t₀+L and add no special charge. With zero loss the usual discriminant bound suffices everywhere. Every state must satisfy

    min_{0≤g≤allowed limit} μ(g) + local price > base/n.

The prefix minimum is constant once the allowed limit includes the zero-cutoff tail. At larger v₀ the vertical charge cannot decrease. The inequalities contradict failure of the proper cut. The small off-family alternative of the linear core bound and the separate on-G charge apply unchanged. The following are the exact lower margins rounded down.

| Cap b | Loss L | Partitions | Local states | Margin |
|---:|---:|---:|---:|---:|
| 11 | 0 | 195 | 39,340 | 175458 |
| 10 | 1 | 139 | 24,593 | 83211 |
| 8 | 2 | 67 | 8,762 | 325335 |

At this degree alone the replay adds 74 signed rank comparisons, 401 partitions and 72,695 local states. The proper-cut charge plus the on-coefficient charge is 126836847498094068250649937685364350928.

## Further changes to the split calculation

Use the split at 7D and 8D for the Early height corner as well as the first Middle and Peel corners. Every other Early and Middle corner is unchanged.

| Source | m | H | V | W | L | U |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 66 | 5400 | 158 | 64 | 16 | 32 |
| Early height | 121 | 3600 | 289 | 119 | 29 | 60 |
| Early degree and index | 121 | 7300 | 289 | 119 | 29 | 60 |
| Middle | 1600 | 59520 | 3833 | 1624 | 408 | 808 |
| Peel | 2200 | 400000 | 5271 | 2112 | 528 | 1118 |
| Tall linear | 12000 | 250000000 | 28753 | 11490 | 2959 | 6000 |
| Tall quadratic | 12000 | 250000000 | 28753 | 11490 | 2959 | 6213 |
| Tall five | 12000 | 250000000 | 28753 | 11490 | 2959 | 5900 |
| Short and WideSix | 18000 | 364500 | 43129 | 18180 | 4545 | 9429 |

The Tall linear corners are (3,3,7,11) and (2,2,6,17). Tall quadratic uses (2,2,6,15) and last exponent at least two. Tall five uses (2,2,5,21). The Short corners are (355,15,5,15), (380,14,5,14), (410,13,5,13), (450,12,5,12), (500,11,5,11) and (540,10,5,10). The same source pays for (440,14,6,14) at index six or seven. The verifier checks the last price against the Tall linear envelope.

* Change the E2c slope to 45500.
* Extend J7 and K7 to jet degree ten and weighted degree 11D. Set the J7 slope to 1800.
* Extend Q1, Q2 and Q2high through 15D. Q2high now runs to degree 14, uses V=116000 and slopes i=1710,j=285 on the ordinary P test, covering heights 95 through 560.
* Extend the upper E1, E2d and all E3 rows to 17D. At degree 13 change the ordinary C slopes to i=40100,j=2500. All linear cases at degree 14 use the highest-index test above.
* Use the following source changes relative to the E3x caps. Degree 14 takes V=2267657, H=85000000000. Degree 15 takes V=2237657, H=74000000000 and slope 37500. Degree 16 takes V=2197657, H=74000000000 and slope 35000. The latter two use the pointwise comparison.
* Extend E5 through height 355 and weighted degree 21D. Keep its previous source through degree 17 and use V=900000 and slope 16000 for degrees 18 through 20.

Over all coefficient branches, the on-family charge may now use height 558 and value degree 12. Since δ≤17D in these branches, the characteristic guard 27D<p suffices. Recompute the off-family interpolation bound and every moment inequality at A.

## Replay

Run in a fresh Python process with assertions enabled.

```sh
python3 -B scripts/probes/probe_mca_eighth_top.py
```

The [driver](../../../scripts/probes/probe_mca_eighth_top.py) checks coverage
and the final bill. The [coefficient verifier](../../../scripts/probes/eighth_ordinary_sections.py)
reconstructs the 42 rational identities, recomputes the local comparisons
and checks every entry of the [degree-14 price table](../../../scripts/probes/eighth_top_prices.py).
The numerical bound uses only (1). The sharper row bounds are independent
of the price table.

Across the 24 coefficient alternatives there are 4670 rank comparisons, 775 partitions and 129072 local states. The full replay checks 24 uniform cuts and 17956 signed or coefficient comparisons. It covers 183828 shapes. The prefix costs 13276485592515500694863707277082503042, and the pair alternative costs 126874437900016307300944448469058662912 before the prefix. The largest total bill is 154090808726897512888812584974060975170 at the direct profile (235,5,6,2,4), leaving 4378895061143540009569552840549315 unused.


The reduction to the normalized rows, the geometric estimates and the
assembly of the safety bound remain written. The arithmetic does not
determine the exact first failure.
