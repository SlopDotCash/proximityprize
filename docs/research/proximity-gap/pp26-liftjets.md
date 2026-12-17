# Exact contact kernels for sparse weighted jet layers

**Status: kernel-checked local algebra and rank formula. No new production
threshold.** The result supplies the previously written noncancellation step
in [the slot-cap argument](jet-rectangle.md#application-to-contact-at-a-received-site).
It also gives an exact contact rank for arbitrary finite sparse subsets of
one weight layer, stable under arbitrary higher Taylor terms. It assumes no
rank estimate, determinant nonvanishing, characteristic bound, or geometric
counting input.

[Lean source](../../../ArkLib/Research/ProximityGap/Frontier/PrizeLiftJets.lean)
· [standalone exact regression](../../../scripts/probes/probe_pp26_liftjets.py)

## The local theorem

Let R be any commutative ring, J any index set, and use source letters
H₀ and Hⱼ for j in J. The distinguished H₀ in this statement corresponds to
H₁ in the usual jet numbering; it is not the homogeneous zeroth jet slot.
Let Vⱼ be independent polynomial variables. Set L₀=1 and Lⱼ=Vⱼ.
Choose arbitrary integers vᵢ≥0 and arbitrary polynomials
Aᵢ(T,V) in R[V][T]. Define the actual substitution

\[
 \Phi(H_i)=T^{v_i}\bigl(TA_i(T,V)-L_i(V)\bigr).
\]

For a finitely supported exponent vector a, write

\[
 |a|=\sum_i a_i,\qquad b(a)=\sum_i v_i a_i,
 \qquad \mathrm{wt}(a)=b(a)+|a|.
\]

Fix any nonzero polynomial Q whose monomials all have weight w, and put
r=deg Q, its maximum ordinary total degree. Then

\[
 [T^q]\Phi(Q)=0\quad(q<w-r),\qquad [T^{w-r}]\Phi(Q)\ne0.       \tag{1}
\]

There is a coefficient witness, stronger than nonvanishing. For **every**
monomial a of Q with |a|=r, delete its distinguished exponent to obtain a⁺.
Then

\[
 [V^{a^+}T^{w-r}]\Phi(Q)=(-1)^r[H^a]Q.                       \tag{2}
\]

All quantifiers are unrestricted: the index set need not be finite, every
individual polynomial has finite support, the higher terms Aᵢ may be unrelated,
and R may have zero divisors or positive characteristic. The sign is a unit,
so no division or nonzero-integer assumption enters the proof.

For every cutoff m≥0, the exact contact kernel on this weight layer is

\[
 \Phi(Q)\equiv0\pmod {T^m}
 \quad\Longleftrightarrow\quad
 b(a)\ge m\text{ for every }a\in\operatorname{supp}Q.           \tag{3}
\]

Here congruence means vanishing of every coefficient below m. The formal
statement uses the finite vector of these coefficients.

Over any field K, let S be **any finite set** of distinct exponent vectors
of weight w. There is no downward-closure or rectangular-support hypothesis.
The contact map on span{Hᵃ:a∈S} has exact rank

\[
 \boxed{\operatorname{rank}(\Phi\bmod T^m)
       =\#\{a\in S:b(a)<m\}.}                               \tag{4}
\]

Lean states the rank as the dimension of the span of the actual truncated
monomial images. It proves their independence after discarding the zero
columns. This is a rank computation, not a theorem conditional on that rank.

## Proof

The monomial image factors as

\[
 \Phi(cH^a)=T^{b(a)}c\prod_i(TA_i-L_i)^{a_i}.
\]

Its coefficient at b(a) is exactly c(-1)^|a|V^{a⁺}, and all earlier
coefficients vanish. On the weight-w layer, b(a)=w-|a|. Thus the first
possible coefficient is w-r, and only the length-r monomials can contribute.
Two such monomials with the same a⁺ coincide: their missing exponents are
both r minus the sum of the retained exponents. This proves (2) and (1).

For (3), if a visible monomial occurs, a longest monomial is also visible
and (1) supplies a nonzero coefficient below m. Conversely every column
whose base order is at least m vanishes below m. Apply (3) to any linear
combination of the visible monomials to prove their independence. The
invisible columns are zero, proving (4).

This proof uses neither Taylor factorials nor a choice of sample points.
The independent coefficient witness is why small characteristics and higher
perturbations do not cause a rank drop in this particular weight layer.

## The translated jet and the previously missing step

Use the usual slots H₁,H₂,… and V₁,V₂,…, with V₀=1. Give Hᵢ and Vᵢ weight i.
For nonzero weighted-homogeneous Q of weight w, set

\[
 P(V)=Q(V_i-V_{i-1}),\qquad r=\deg Q.
\]

Record output weight by replacing Vᵢ with TⁱVᵢ. The composite substitution is

\[
 H_i\longmapsto T^{i-1}(TV_i-V_{i-1}),
\]

which is the preceding theorem with vᵢ=i-1 and Aᵢ=Vᵢ. Consequently

\[
 \boxed{\min\{\mathrm{wt}(d):d\in\operatorname{supp}P\}=w-r.} \tag{5}
\]

Lean verifies the equality between the composite substitutions and verifies
that the weight recorder keeps each coefficient exactly. Its final theorem
states both the lower bound on **every** surviving output monomial and the
existence of one attaining equality.

In `jet-rectangle.md`, the Euler projection extracts the weight-w polynomial
Q₀, and x denotes its longest monomial length. Equation (5) is exactly the
claim that its translated image has a surviving term of weight w-x. Combined
with the written projector estimate, this gives the written chain

\[
 w-l-su\le w-x\le w-r_{\min},
 \qquad l\ge r_{\min}-su.
\]

The projection estimate itself is not formalized here. Neither are the
symmetric-function kernel computation, the polarization argument giving the
rectangle bound, or the inverse-series argument for the reverse slot bound.
No improvement to the seven numerical entries is claimed.

The rank theorem (4) applies to the lifted substitution on a **single fixed
input-weight layer**. It must not be summed over different weight layers
without proving that their images remain independent. In particular it is
not the entire pooled local-rank formula used by
[mca-derivative-products.md](mca-derivative-products.md).

## Field, grid, rate and budget scope

Equations (1)–(3) and (5) hold over every commutative ring. Equation (4) holds
over every field, with no cardinality bound. They involve no evaluation grid,
so they remain available in the local polynomial ring at every site of any
injective grid, whenever that local step has the stated translated-jet form.
Extra independent scalar or site parameters can be put in the coefficient
ring; the rank statement uses a field of coefficients.

The production context of `mca-derivative-products.md` has
n=2³⁰, k=2²⁹, rate 1/2, every positive finite width, every injective grid,
p at least the BLS scalar prime, and tolerance 2⁻¹²⁸. At the smallest field its
budget is 154095187621958656428822154526901524485. This local result introduces
no further restriction on those parameters. It also has no rate or budget
restriction when used at other parameters.

The written MCA first-failure floor there remains 344548886. This work does
not prove its global geometric inputs, its full interpolation rank formula,
its component count, or an end-to-end operational bound. The precise gain is
an unconditional formal local coefficient theorem and exact sparse-layer
rank theorem replacing a written monomial assertion. The perturbation-stable
rank formulation is additional to that assertion; no priority claim outside
this development is made.

## Verification and formal interface

The namespace is `ProximityGap.PrizeLiftJets`. The main declarations are:

| Declaration | Checked content |
|---|---|
| `liftedChart_monomial` | Actual substitution equals the factored column |
| `liftedChart_lowest_coefficient` | Exact signed coefficient (2) |
| `homogeneous_lifted_order` | Exact first nonzero Taylor order (1) |
| `truncatedChart_eq_zero_iff` | Complete contact kernel (3) |
| `truncatedChart_linearIndependent` | Independence of all visible sparse columns |
| `truncatedChart_finrank` | Exact rank (4) |
| `recordWeight_translatedJet` | Concrete translated-chart identification |
| `recordWeight_coefficient` | Exact weight recording, without coefficient loss |
| `translatedJet_minimum_weight` | Minimum-weight identity (5) |

Run:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeLiftJets.lean
python3 -B scripts/probes/probe_pp26_liftjets.py
```

The eight printed main theorem axiom sets are all contained in
`{propext, Classical.choice, Quot.sound}`. There are no admissions, new
axioms, numerical decision oracles, or externally assumed mathematical
results. Imports are from Mathlib; no campaign residual is imported.

The independent regression expands the original products sparsely, records
output weights, and performs exact Gaussian elimination. Its default run
checks 516 recording identities, 613 monomial leading identities, 26055
coefficient/kernel cases, 4704 ranks, and two negative controls. Full
standard expansions cover 1–5 slots and weights 0–12. Perturbations cover
1–4 slots through weight 7; ranks cover 1–4 slots through weight 8, every
cutoff 0 through w+1, and full and alternating sparse subfamilies.
Coefficient tests run over integers and modulo 2, 3, 4, 8, 9, 12, 101 and
the BLS scalar prime. Ranks use rational arithmetic and the prime moduli
2, 3, 5, 101 and BLS. These finite tests are computational evidence and
regressions, not the justification for characteristic-uniform statements.

One negative control is H₁+1: its translated image is V₁, so dropping the
common-weight hypothesis loses the constant coefficient. Another identifies
two distinct lower letters, causing a rank drop. Both hypotheses are retained
in the formal theorem. No remaining claim in this note is presented as a
conjectural production solution.
