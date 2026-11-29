# Second-prime half-rate Johnson pivot (`e = 314,491,699`): first-order surface bank and algebra

**Status: the pivot is OPEN.** No theorem in the repository decides it: none shows that every
received pair has at most `B₂` MCA-bad scalars at `e = 314,491,699`, and none exhibits a pair
with more. `full-prize-review.md` on `main` (at `622f3c924`, 2026-11-27) lists the direction at
this count as open, keeps the second-prime half-rate MCA entry at `313,250,001–380,283,564`, and
records a separate partial reduction of an overrun (`folded-radial-mca.md`). This note records two
kernel-checked Lean modules that supply building blocks for a planned first-order
(hidden-derivative, `d = 1`) attack on the pivot, and separates them from the rest of the plan,
which is written only as an outline and has no artifact in the tree.

An earlier version of this note was titled "Pivot Closure" and cited a third module
`PivotHalfDrdosClosure.lean` and a verifier `scripts/probes/pivot_half_drdos_closure.py`.
**Neither file exists in the repository, nor on any swarm branch or worktree examined during
review.** Every statement that depended on them (all bad-scalar budget totals, the rational
Farkas certificates, the two-factor pair check, and the reduction `half_pivot_sign_reduction`
into `SecondPrimeJohnsonPivot.half`) is therefore unverified and is listed as such below.

## Parameters and target

- **Prime field (`p₂`):** `PrizeShapePrimeP30Second.P = 2^30 * (2^129 + 13) + 1`, smooth subgroup
  `H = μ_{2^30}`.
- **Half-rate RS parameters:** `n = 2^30 = 1,073,741,824`, `k = 2^29`, `d = k - 1 = 536,870,911`,
  `e = 314,491,699`, `t = n - e = 759,250,125`.
- **Budget:** `B₂ = 2n = 2^31 = 2,147,483,648` bad scalars.
- **Pivot criterion (`SecondPrimeJohnsonPivot.half`, on `main`, kernel-checked):** the MCA error at
  exactly `314,491,699` errors is within the 128-bit tolerance if and only if `mcaDeltaStar`
  lies strictly above the finite Johnson radius, and it exceeds the tolerance if and only if
  `mcaDeltaStar` lies strictly below. Deciding the pivot therefore needs either the bound
  "at most `B₂` bad scalars on every received pair" or a pair with more than `B₂`.

## What is kernel-checked

Both modules compile against `main`, contain no `sorry`, no `native_decide` and no custom axiom,
and every `#print axioms` report is within `{propext, Classical.choice, Quot.sound}`. The
numeric certificates use `decide +kernel` (kernel evaluation).

### `ArkLib/Research/ProximityGap/Frontier/PivotHalfDrdosAlgebra.lean` (Mathlib only)

Commutative algebra over an arbitrary commutative ring, with no reference to codes:

- `dvd_det_of_potentials`: if `X ^ W r c ∣ M r c` for every entry of a square matrix over `R[X]`
  and integer potentials satisfy `u r + v c ≤ W r c`, then `X ^ S ∣ det M` for every
  `S ≤ ∑ u + ∑ v`.
- `FirstOrderContact A B k` is a **definition**: a pair of families of polynomial identities on
  the homogeneous slices of `A, B ∈ R[T][U]`. From it the module derives
  `homSlice_eq_zero_of_contact`, `biMult_of_contact`, `tight_slice_coeffs`,
  `tight_a_coeff_eq_zero_of_ge_degB`, `forced_slack_of_degB_zero`,
  `tight_b_coeff_eq_zero_of_a_div` and `syzygy_biMult_ge_succ` (`T B + U A` has bi-multiplicity
  `≥ k + 1`). The module does **not** prove that the shifted jet
  `A(T, T(Y₁ + E)) Y₁ + B(T, T(Y₁ + E))` of an actual interpolant vanishing to order `k`
  satisfies `FirstOrderContact`; that translation is written only.
- `det_sylvMat_syzygy` and `det_sylvMat_deriv_eq_lc_mul_reducedDisc`: determinant identities for
  the locally defined matrix `sylvMat` (and `reducedDiscMat`). No lemma identifies `sylvMat` with
  Mathlib's `Polynomial.sylvester` / `Polynomial.resultant`.
- `linear_factor_site_card_le`: a root count. If `q` of degree `≤ d` agrees with `u₀ + z u₁` on
  at least `t` sites and `c q + g₀ ≠ 0` has degree `≤ d + d_c`, the sites where
  `c(x)(u₀ + z u₁)(x) + g₀(x) = 0` number at most `(n - t) + (d + d_c)`.

### `ArkLib/Research/ProximityGap/Frontier/PivotHalfDrdosSurfaces.lean`

Existence of interpolation objects at the pivot parameters, over any field and any injective
length-`2^30` domain:

- `ks_order_surface` (Case I surface). Given polynomials `v₀, v₁` of degree `≤ d` that agree with
  `u₀, u₁` on a core `U` with `|U| ≥ Hcut = t + 80,000,000 = 839,250,125`, there is a nonzero
  trivariate `Q(X, Z, Y)` of `Y`-degree `≤ 19`, `(Z, Y)`-degree `≤ 440` and `(1, d)`-weighted
  `(X, Y)`-degree `< 16 t - 3 d = 10,537,389,267` such that `Q(X, g, q(X)) = 0` for every scalar
  `g` and every `q ≠ v₀ + g v₁` of degree `≤ d` agreeing with `u₀ + g u₁` on at least `t` sites.
  The integer surplus `+447,386,911` is `ks_rank_surplus`. The construction needs a core larger
  than `t`: for cores of size `≤ t`, `PivotFactoredObstruction.half_pivot_factored_no_room` (on
  `main`) shows the same dimension test has no room for any multiplicity `r ≤ 155,925,516`, in
  particular none at the multiplicity `r = 16` used here.
- `anchor_symbolic_certificate`: a primitive `FirstOrderSymbolicCertificate` with
  `(m, M, μ, h) = (15, 2, 21, 292)` (integer surplus `+1,603,007,627`, `anchor_slot_surplus`),
  obtained from the canonical
  `exists_finite_firstOrder_symbolic_certificate_of_heightSlotCount`.
- `df2_symbolic_certificates`, `df1_high_symbolic_certificates`,
  `df1_low_symbolic_certificates`: the same existence statement for the 5 + 28 + 45 tabulated
  `(m, M, h)` surfaces.
- `df2_final50_certified`, `df1_high_final50_certified`: integer inequalities
  `n * mcaRank + final50McaRhs < mcaDim` for the tabulated surfaces, evaluated **at the lower
  corner `(Wlo, hlo)` of each bin only**. `mcaSymCount` and `final50McaRhs` are defined in this
  module and are not connected by any Lean theorem to cofactor counts of a factor of the anchor;
  nor is their antitonicity in `(W_f, h_f)` proved, so extension from the corner to the bin is
  written only.
- `df2Bins_cover`, `df1HighBins_cover`: the bin tables cover the stated rectangles.

None of these statements mentions `epsMCA`, `mcaError` or a set of bad scalars.

## What is not in the repository

The following items were asserted by the earlier version of this note. No Lean file, probe or
log in the tree reproduces any of them.

| Claimed item | Status |
| :--- | :--- |
| `PivotHalfDrdosClosure.lean` (`concave_chord_le`, `farkas_dual_sound`, `farkas_infeas_sound`, `ks_caseI_budget_lt`, `caseII_df1_all_pairs_safe`, `half_pivot_sign_reduction`) | file absent |
| `scripts/probes/pivot_half_drdos_closure.py` (identities mod 101, 40-bin `Fraction` Farkas certificates) | file absent |
| Case I total `≤ 1,717,114,223 < B₂` | unverified number |
| Case II ordinary factor total `1,483,058,724 < B₂` | unverified number |
| Case II `d_f = 2` worst total `1,589,742,870 < B₂` | unverified number |
| 40 low/mid `d_f = 1` bins closed by a coupled-`w_f` LP | unverified; no certificates in tree |
| 1,698 two-factor pairs, worst total `2,089,780,862 < 2^31` | unverified number |

## Written plan (unverified outline)

The intended argument, recorded so that a later attempt can reuse the kernel-checked pieces:

1. **Dichotomy** on the largest joint core `U` of an affine head: `|U| ≥ Hcut` (Case I) or every
   core has `|U| < Hcut < e + d = 851,362,610` (Case II).
2. **Case I.** The head contributes at most `n - |U| ≤ 234,491,699` bad scalars
   (`PivotFactoredObstruction.mcaEvent_head_budget_le`, on `main`, not instantiated at these
   numbers). For every other bad scalar `g`, each witness `q` satisfies `Q(X, g, q(X)) = 0` on the
   surface of `ks_order_surface`. Converting that vanishing into a count of bad scalars (the
   "sparse Gauss-graph + Veronese" allocation of the earlier note) is not formalized and not
   written out.
3. **Case II.** Factor the anchor `F₁ = A Y₁ + B`. Ordinary (`d_f = 0`), `d_f = 2` and high
   `d_f = 1` factors are to be eliminated by the `Final50Order` surplus inequalities; low/mid
   `d_f = 1` factors by an LP over the surfaces of `df1LowSurfaces`, using the contact, syzygy and
   reduced-discriminant identities of `PivotHalfDrdosAlgebra`. The factor decomposition, the
   meaning of `final50McaRhs`, the LP itself and the final allocation of bad scalars to factors
   are all unformalized.

Until steps 2 and 3 exist as proofs, the half-rate second-prime MCA entry stays at its interval on
`main`; this note does not change any threshold in `full-prize-review.md`.

## What a later attempt can reuse

- `ks_order_surface` is unconditional. It complements the obstruction on `main`: with a joint
  core of at least `Hcut` sites an ordinary factored surface exists at multiplicity `16`, while
  for cores of at most `t` sites the dimension count that produces such surfaces has no room
  below multiplicity `155,925,517`. Cores of size strictly between `t` and `Hcut` are covered by
  neither statement.
- The anchor and the 78 tabulated surfaces are instances of the canonical
  `FirstOrderSymbolicCertificate`, so each comes with that structure's `specialization_sound`
  field: after specializing the challenge to any `z`, the interpolant is nonzero and its
  differential specialization vanishes at every polynomial of degree `≤ d` agreeing with
  `u₀ + z u₁` on at least `t` sites.
- `syzygy_biMult_ge_succ` with `det_sylvMat_syzygy` is the least standard algebra here. Under
  `FirstOrderContact A B k` the combination `T B + U A` has bi-multiplicity at least `k + 1`, one
  more than the `k` that follows from `BiMultGe (k - 1)` of `A` and `B` alone, and the determinant
  identity transfers a divisibility of `det (sylvMat (P, T B + U A))` to `det (sylvMat (P, B))`
  for a factor `P` of `A`, at the cost of `T ^ d_P` and a power of the leading coefficient of `P`.
  Using it needs the two missing links named above: `FirstOrderContact` from an actual
  interpolant, and `sylvMat` identified with a resultant.
