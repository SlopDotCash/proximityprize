# Swarm 2026-12-16 — routes refuted or closed

Synthesis of the lane reports under [`reports/`](reports/) (lanes 00, 07, 08, 10, 11, 12, 13,
14, 17, 18, 19, 20, 21, 23). Lanes 18 and 19 were still running when this file was written:
their entries use the report as merged into `claude/fable-swarm-2026-12-16` and are interim.
Lanes 22 and 24 have no report yet and are not covered. Entries follow the
[`DISPROOF_LOG.md`](../../research/proximity-gap/DISPROOF_LOG.md) house style; they are not
copied into that log (the integrator does that).

Each entry carries exactly one evidence label, taken from the lane report and never upgraded:

- **Lean-proved**: an axiom-clean theorem (`propext`, `Classical.choice`, `Quot.sound`) as
  reported by the lane. Names were checked by grep against the integration branch; the
  theorems were not rebuilt for this file.
- **probe-backed**: an exact or validated computation with a script and a recorded output
  under `scripts/probes/`.
- **analysis only**: a written argument, not formalised or probed.

Where several lanes hit the same wall the entries are merged. None of these entries narrows
a prize bracket. All of them concern routes, not the targets themselves.

---

## 2026-12-17 · The identities cannot tell F_p from a field with a proper subfield

**Evidence: Lean-proved.** Lanes 10, 11, 21.

Three lanes found countermodels in which every identity they used holds and the wall is
false. For `G ⊆ K ⊊ L`, the period of `G` over `L` at `b` is the `K`-period at `Tr b`. Some
`b ≠ 0` then has `η_b = |K| − 1`, so any Salem constant is at least `√|K^×|` (lane 10). The
tower identities of lane 11 hold in every commutative ring. `saturated_model` gives, for
every prime `p`, a primitive character of `F_{p²}` and one `b ≠ 0` at which every
multiplicative subgroup of `F_p` has period `|H₀|` at every tower level. Over `F_{p^e}` with
the domain in the base field, `DCEnergyBound` fails as soon as
`|K|(|F|·W_r + n^{2r}) < |F|·n^{2r}`; at Goldilocks³ it fails at `r = 3` (lane 21). For
fixed `q`, `2^k | q^e − 1` forces `2^k ≤ (q² − 1)e`. So the function-field analogue of the
wall (the braid-homology route of 2606.26440) lives in a super-thin regime, where it is
false. Routes closed: function-field and homological transfer; arguments whose only inputs
are the tower recursion identities; target (C) read literally over an extension field. Any
proof of (C) must use that `p` is prime. That "no argument from these identities alone can
work" is the lanes' reading of the countermodels, not itself a theorem. The production
statement is untouched. In-tree precedent: `_R389UniformWickBudgetRefuted` (lane 08 §8).

[Lane 10 §3](reports/lane-10.md) ·
[Lane 11 §8.1](reports/lane-11.md) ·
[Lane 21 §1](reports/lane-21.md) ·
[`_S16L10FunctionFieldSubfieldWall`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L10FunctionFieldSubfieldWall.lean)
(`sum_trace_eq_sum_base`, `exists_subfield_period_eq_card`, `salem_constant_ge_of_subfield`,
`kerTr_sum_eta_re_ge`, `two_pow_le_of_dvd_pow_sub_one`) ·
[`_S16L11TowerBarrierNoGo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11TowerBarrierNoGo.lean)
(`saturated_model`, `subgroupSum_traceChar_eq_card`) ·
[`_S16L21ExtensionFieldBaseDomain`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L21ExtensionFieldBaseDomain.lean)
(`not_dcEnergyBound_of_subfield`, `goldilocks_cubic_wall_hypothesis`)

## 2026-12-17 · Pair-level statistics cannot close depth five

**Evidence: Lean-proved.** Lane 07; cited by lane 20 §6.2.

Under the canonical-slot decoder, depth five needs a bound on the full ordered 5-energy
`T5`. The witness is the G102 Erdős–Turán and interval hybrid at
`(b, M) = (33554393, 32)`, with `|S| ≤ 2^30`. It has pair concentration at most 64, pair
energy at most `64|S|²` over every window, and every rich-shift tail obeys
`τ³·#{r ≥ τ} ≤ 64³|T|`. Yet `J5(S)·C(110,5)²·105! > 219‼·(2^30)^5`; the probe puts the excess
at `2^3.53`. So even the true square-root-scale pair statistics of `μ_n` would not close
depth five through any pair-only envelope. This strengthens G102, whose witness violated the
Heath-Brown–Konyagin energy bound. It also closes the Cochrane–Cochrane–Spencer route
(2611.28533), whose output is pair information only.

[Lane 07 §3(a)](reports/lane-07.md) ·
[`_S16L07NearSidonDepthFiveNoGo.depth5_nearSidon_pair_profile_no_go`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L07NearSidonDepthFiveNoGo.lean) ·
route ledger [`s16_l07_depth5_ledger.py`](../../../scripts/probes/s16_l07_depth5_ledger.py)

## 2026-12-17 · The bilinear incidence chain needs a log-free constant below 2^14.43 at depth five

**Evidence: Lean-proved.** Lane 07.

The conditional consumer reduces depth five to a weighted Szemerédi–Trotter hypothesis
`BilinearSzT Γ C` plus a pair-energy bound. For every `Γ` with `|Γ| = 2^30` and every
`C ≥ 2^15`, the chain's main-branch output exceeds the depth-five budget. The exact ceiling
is `C < 2^14.43`, or `C < 2^12.84` with the true `T2 ≈ 3n²`. With Lewko's log-free constant
(`C ≥ 27`), every `T2 ≥ 2^70` fails; for every `C ≥ 1`, every `T2 ≥ n^{5/2}` fails. Lane 07
checked the core of Lewko's proof (2609.27023). It supplies the hypothesis only in a logged
form, with `C ≈ 1728·a·b ≈ 2^24` at production, `2^9.55` above the ceiling (lane 07's
reading of the paper). Lane 07 concludes that the route is dead at `n = 2^30` with every
available incidence input.

[Lane 07 §3(b), §5](reports/lane-07.md) ·
[`_S16L07BilinearConstantCeiling`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L07BilinearConstantCeiling.lean)
(`bilinear_chain_constant_ceiling`, `lewko_constant_energy_threshold`) ·
[`_S16L07BilinearSzTDepthFiveConsumer.bilinear_chain_fails_at_hbk_scale`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L07BilinearSzTDepthFiveConsumer.lean)

## 2026-12-17 · Möbius pointwise energy transfer is vacuous for subgroups

**Evidence: probe-backed.** Lane 07.

The pointwise transfer of 2611.26661 turns small sumsets into small energy. For a subgroup
`Γ + λΓ^{-1} = Γ + λΓ`, and `|Γ + λΓ| ≥ n^{3/2}/8`. The resulting bound is at least
`n^{11/3}/64 = 2^104`, against the trivial `E2 ≤ n³ = 2^90` at `n = 2^30`.

[Lane 07 §2](reports/lane-07.md) ·
[`s16_l07_depth5_ledger.py`](../../../scripts/probes/s16_l07_depth5_ledger.py) (part E)

## 2026-12-17 · Four depth-five side routes give no gain

**Evidence: analysis only.** Lane 07.

None of these has an artifact. Stepanov run along the tower `μ_2 ⊂ … ⊂ μ_n`: the savings
are subadditive over cosets, and `F_p` has no Frobenius additivity to exploit. Short vectors
of the prime ideal `𝔭 ⊂ Z[ζ_n]`: by pigeonhole they exist for `p < 2^278`, so emptiness is
impossible and counting them is the Fourier moment again. Sparse-polynomial root bounds give
sup bounds, while `T5` needs averages. Rudnev's point–plane bound cannot be balanced here
(`|P| = n|R|² > |Π|`).

[Lane 07 §4](reports/lane-07.md)

## 2026-12-17 · Vinogradov-system bounds are vacuous for the linear energy of μ_n

**Evidence: Lean-proved.** Lane 08.

The linear energy is the degree set `{1}` of a Vinogradov count, and a larger degree set
transfers back only through `E_s ≤ q^{k−1}·J_{s,k}`. With `k ≥ 2`, `ρ > 1/(k+1)` and any
saving `η ≤ 1/4`, the resulting exponent never beats the trivial `E_s ≤ |G|^{2s−1}`. So even a
prime-field theorem of the shape of Lewko's 2611.34837 would say nothing about `E_s`. The
theorem itself needs `F_{p^n}` with `p` fixed. Higher-degree systems on `μ_n` are no source
of curvature: from degree `n − 1` on the count is exactly diagonal. Efficient congruencing
has no engine here: `μ_n` has no translation-dilation invariance and no `p`-adic hierarchy
(analysis).

[Lane 08 §1–2](reports/lane-08.md) ·
[`_S16L08VinogradovSubgroupSystems`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L08VinogradovSubgroupSystems.lean)
(`lewko_exponent_never_beats_trivial`, `rEnergy_le_card_pow_mul_vinoCount`,
`vinoCount_eq_of_Icc_subset`)

## 2026-12-17 · Constant-one DCEnergyBound is false as a statement about every prime

**Evidence: Lean-proved.** Lane 08.

`¬ DCEnergyBound μ_32 2` in `F_449`: `449·5664 − 32^4 = 1494560 > 1379328 = 449·3·32²`. This
is a small field (`θ ≈ 0.57`) and refutes only the claim that the constant-one bound holds for
every prime and every depth. Lane 08 classified the 80 modules that mention the bound. Apart
from the already-refuted `UniformSubgroupWickBudget`, every Lean statement assumes it for
the field in hand. The prime-quantified claims are in prose. Every consumer reads a single
depth, so restating with a constant `K` loses nothing.

[Lane 08 §7–8](reports/lane-08.md) ·
[`_S16L08ConstantOneCounterexample.not_dcEnergyBound_mu32_two`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L08ConstantOneCounterexample.lean) ·
[`s16_l08_small_violation.py`](../../../scripts/probes/s16_l08_small_violation.py)

## 2026-12-17 · Constant-one DCEnergyBound fails for a large share of primes in exact censuses

**Evidence: probe-backed.** Lane 08.

In integer-exact censuses at `n = 64 … 1024` (`θ ≈ 0.32–0.46`) the constant-one bound fails
for 10% to 35% of primes. At `n = 2048, 4096` (`θ ≈ 0.44–0.55`) it fails at each depth 2 to 5
for 34% to 47%. Failure is generic in these cells, not confined to structured primes. This
closes, in the probed cells, Chebyshev over a prime family with Poisson variance for the
constant-one target (`_CreateWraparoundVariance`). The least constant `K*` making all depths
2 to 30 hold has its 90% quantile at most 1.09 in every cell. Lane 08's production figure (a
failure probability of about 0.4 per prime, depths 38 to 160) comes from an untested
independent-coset model and is not counted here. No datum combines production thinness with
a subgroup larger than 64.

[Lane 08 §4, §10](reports/lane-08.md) ·
[`s16_l08_dc_fluctuation.py`](../../../scripts/probes/s16_l08_dc_fluctuation.py) ·
[`s16_l08_periods.py`](../../../scripts/probes/s16_l08_periods.py)

## 2026-12-17 · Decoupling along μ_n ⊂ μ_2n has no contraction

**Evidence: probe-backed.** Lane 08.

An `ℓ²`-decoupling or congruencing induction along the tower needs the doubling constant
`κ = D_r(2n)/(2^r D_r(n))` to be at most `1 + (summable error)`. Over 600 primes, levels
64 → 128 → 256, `κ_0 > 1` already in characteristic zero (1.012 to 1.127). At a fixed prime
`κ` ranges from 0.21 to 16.2 at `r = 6`. The pure terms carry only a `2^{1−r}/κ` share of the
level-`2n` energy; the rest are mixed sibling moments that the level-`n` statement does not
control.

[Lane 08 §5](reports/lane-08.md) ·
[`s16_l08_dc_fluctuation.py`](../../../scripts/probes/s16_l08_dc_fluctuation.py)

## 2026-12-17 · The first odd-degree chain step (cubic twist) moves no mass

**Evidence: probe-backed.** Lane 08.

In 41 small fields, at least 99.96% of wraparound solutions violate the cubic equation, so
`J_r` (the `{1,3}` count) equals its characteristic-zero value up to `W2 ≤ 4.5·n^{2r}/p²`.
The whole excess sits in the first step. A sup bound on `Σ e_p(ax + bx³)` controls only
`J_r ≤ E_r`. Pointwise lower bounds on the twisted energies lose a factor 20 to `p`. At
depth two the statement is a theorem in every field with `3 ≠ 0` (`cubic_pair_classification`).

[Lane 08 §11](reports/lane-08.md) ·
[`s16_l08_cubic_twist.py`](../../../scripts/probes/s16_l08_cubic_twist.py) ·
[`_S16L08CubicTwistDepthTwo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L08CubicTwistDepthTwo.lean)
(`cubic_pair_classification`, `linear_pair_violates_cubic`)

## 2026-12-17 · A local barrier recursion along the 2-power tower cannot lower the bound

**Evidence: Lean-proved.** Lane 11.

Lane 11 proved the exact cross-level recursion: the two children of a period are the roots of
`2X² − 2P_b X + Σ_u P_{b(1+ζu)}`. The derived barrier estimate is an identity
(`barrier_tight`), and its only input beyond the parent sup is the sibling product. Any local
step from parent-level norms (parent sup and any product bound) returns a child bound at
least as large as the parent bound (`barrier_optimal`, `iterated_local_bound_ge`). In
square-root units the constant grows by at least `√2` per level. At the target product size
it grows by `(√2+√6)/2`, and this is attained. The tower transports the wall without loss
and without gain.

[Lane 11 §1 item 3, §8.1](reports/lane-11.md) ·
[`_S16L11TowerBarrierNoGo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11TowerBarrierNoGo.lean)
(`barrier_optimal`, `iterated_local_bound_ge`, `relative_constant_inflates`,
`barrier_inflation_attained`) ·
[`_S16L11TowerQuadraticRecursion`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11TowerQuadraticRecursion.lean)
(`child_quadratic`, `barrier_tight`, `barrier_inflation`)

## 2026-12-17 · The period tower does not behave like a branching random walk

**Evidence: probe-backed.** Lane 11.

A branching random walk would give a second-order coefficient `3/2` in the maximum of the
periods. Over 1,464 primes with `n ≥ 64`, `log₂ d` from 6 to 24, the fitted coefficient is
`0.508 ± 0.014`. That is the independent-leaf (REM) value `1/2`; the BRW value is excluded
by more than 30 standard errors. An extension to `β = 5.33` gives `0.518 ± 0.032`. Ancestor,
sibling and clustering statistics sit at their independent values. Multiplicative-chaos
methods (2611.05492) need constant variance per scale; the tower's variance profile is
geometric. This refutes BRW as a model of the data in the probed range (`log₂ d ≤ 26`), not
as a mathematical statement.

[Lane 11 §1 item 2, §5 item 1, §8.2](reports/lane-11.md) ·
[`s16_l11_brw_rem.py`](../../../scripts/probes/s16_l11_brw_rem.py) ·
[`s16_l11_sibling_mgf.py`](../../../scripts/probes/s16_l11_sibling_mgf.py)

## 2026-12-17 · Sibling exponential-moment factorisation is the leaf statement in disguise

**Evidence: Lean-proved.** Lane 11.

`telescoping` is an exact identity: the leaf exponential moment is the base moment raised to
`2^k`, times the product of per-level sibling ratios. So `SiblingMGFFactorization` at the
saddle rate, with the weighted budget, is a reformulation of the leaf bound, that is of
relation-count control at depth `≍ log d`. There is no sibling-independence statement
weaker than the deep rung. `max_lt_of_siblingFactorization` is conditional on it. Any
Chernoff-type bound also misses the second-order term of the maximum (analysis).

[Lane 11 §8.3](reports/lane-11.md) ·
[`_S16L11SiblingMGFTelescoping`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11SiblingMGFTelescoping.lean)
(`telescoping`, `max_lt_of_siblingFactorization`)

## 2026-12-17 · Low and fractional moments cannot control the maximum period

**Evidence: Lean-proved.** Lane 11.

Three Lean facts close the low-moment programme. Markov over the dilates gets worse as the
moment order drops (in-tree `_DoorIVFractionalMomentNoMaxGain`). Bounded kurtosis pins the
first moment at the square-root scale (`l1_floor_of_kurtosis`), so a Harper-type gain
`(log log)^{−1/4}` is the most the dual first-moment route could give. The last level of the
tower carries exactly half the variance in aggregate over `b` (in-tree `twisted_secondMoment_eq`),
so the martingale CLT behind the Soundararajan–Xu criterion has no tower analogue. The
dual-side loss of the full factor `√d` is lane 11's analysis and probe and is not counted
here.

[Lane 11 §1 items 4–5, §5 items 3–4](reports/lane-11.md) ·
[`_S16L11LowMomentKurtosis.l1_floor_of_kurtosis`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L11LowMomentKurtosis.lean) ·
[`_DoorIVFractionalMomentNoMaxGain`](../../../ArkLib/Research/ProximityGap/Frontier/_DoorIVFractionalMomentNoMaxGain.lean) ·
[`_DyadicParallelogramInvariant.twisted_secondMoment_eq`](../../../ArkLib/Research/ProximityGap/Frontier/_DyadicParallelogramInvariant.lean)

## 2026-12-17 · Fixed-depth moments and curve-genus bookkeeping are vacuous at prize shape

**Evidence: Lean-proved.** Lanes 10, 13.

If the family has size at least `n^r`, a diagonal-size depth-`r` moment is compatible with
`max = n`. At prize shape the family is `F_p^×`, of size at least `n^5`. Assuming Wick, the
first nontrivial depth is `r = 6` at `p = 2^158` and `r = 10` at `p = 2^256` (lane 10). For
every `q < 2^258`, `(q/2^128)² < 4q`. So the Hasse–Weil error term `2g√q` of any curve of
genus `g ≥ 1` already exceeds the whole budget `⌊q/2^128⌋` (lane 13). Adjunction on the image
of `x ↦ (f(x), x^N)` returns only `3d ≤ 2N − 2`, weaker than counting sites (lane 13).
Lane 10's conductor table (a complete-sum bound loses `2^60.6` to `2^109.3` against the
target) is context for these theorems, not part of their evidence.

[Lane 10 §1–2](reports/lane-10.md) ·
[Lane 13 §1, §4 items 5–6](reports/lane-13.md) ·
[`_S16L10FunctionFieldSubfieldWall.fixedDepth_moment_compatible_trivial`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L10FunctionFieldSubfieldWall.lean) ·
[`_S16L13CurveBookkeepingNoGo`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L13CurveBookkeepingNoGo.lean)
(`weil_error_exceeds_budget`, `split_pencil_delta_budget`)

## 2026-12-17 · Maximal estimates give almost every dilate, not every dilate

**Evidence: probe-backed.** Lane 10.

The `L²` maximal-estimate route of 2609.33829 and 2611.26738, transplanted with base point
`b` and radius the prefix length, gives `E_b R(b)²/n ≈ 1.35–1.44` (Rademacher–Menshov scale).
To pass from almost every `b` to every `b` in a family of size `p − 1` needs Chebyshev at
`L^{2r}`, `r ~ ln p`, which is the moment certificate again. Borel–Cantelli has no finite
analogue. The worst `b` is where the excess mass sits. The signed maximal operator is not
covered by G90, but its `L^{2r}_b` bound contains `η_b` at `k = n`.

[Lane 10 §2](reports/lane-10.md) ·
[`s16_l10_family_vs_pointwise.py`](../../../scripts/probes/s16_l10_family_vs_pointwise.py) (section [3])

## 2026-12-17 · Complete-sum, sheaf and circle-method devices have no mechanism at θ < 1/2

**Evidence: analysis only.** Lanes 08, 10, 17.

On a multiplicative group the dipole of a linear phase is linear, so Ebadi's dipole energy
(2612.16798) returns the same family. In Kummer coordinates the conductor drops from `m` to
`m − 1`. Kowalski–Michel–Sawin bilinear bounds need `MN ≥ p^{3/4+δ}`; here `MN = n ≤ p^{0.19}`
(lane 10). Polynomial corners and complete sums (2609.13891): the Weil–Deligne bound for
degree `(p−1)/n` is about `√p`, trivial for `θ < 1/2`. The circle method for quadratic
systems (2611.40098) needs additive translation structure; its minor-arc bound is the
Gauss-period sup itself. The two-source extractor reading is the moment method again
(lane 08). For Ax–Katz and Chevalley–Warning, the substituted degree `(p−1)/n` exceeds the
number of variables by about `2^125` (lane 17).

[Lane 08 per-paper table, §6, refuted routes 7–8](reports/lane-08.md) ·
[Lane 10 §2](reports/lane-10.md) ·
[Lane 17 §4 row 11, §5 item 5](reports/lane-17.md)

## 2026-12-17 · Kopparty–Tamo coset-graph expansion is the period bound, not a certificate for it

**Evidence: Lean-proved.** Lane 14.

Every additive character is an eigenfunction of the Kopparty–Tamo two-step walk. For the
translation set `{0, 1}` the eigenvalue is `|H| + η_a`, so a spectral gap for the two-point
walk is equivalent, with no loss, to the Gauss-period bound. The trace method on the graph
is an additive-relation count, that is the moment ladder. Kopparty–Tamo prove the needed
character-sum input only for subfields or for constant index, which avoids the thin range by
construction. Over a prime field their construction degenerates.

[Lane 14, per-paper table and refuted route 1](reports/lane-14.md) ·
[`_S16L14KTCosetGraphAbelian`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L14KTCosetGraphAbelian.lean)
(`ktWalk_addChar`, `pair_gap_iff_period_bound`, `sum_ktEigen_pow`)

## 2026-12-17 · Trickling-down and real moment depth give nothing on the Paley face

**Evidence: probe-backed.** Lane 14.

The vertex links of the clique complex of `Cay(F_p, μ_n·{1..L})` are disconnected past the
collapse scale. For `n = 32`, `L = 2` there are exactly `n/2` components at every tested
prime, so the link eigenvalue is 1 and trickling-down gives nothing. The sweep is short
(`n ≤ 32`, `p ≤ n^5`). For CharRigid's continuous moment balancing (2612.18599), replacing
the integer depth by a real one changes the Wick-model bound by at most `2.6·10^-6`
relatively at `n = 2^30`, `p = 2^158 … 2^256`. Integrality of the depth is not where the
loss is.

[Lane 14, refuted routes 3 and 5](reports/lane-14.md) ·
[`s16_l14_links_and_exponents.py`](../../../scripts/probes/s16_l14_links_and_exponents.py) (parts T and M)

## 2026-12-17 · Local-to-global testing, matrix rigidity and short-arc feeds stay at or below unique decoding

**Evidence: analysis only.** Lane 14.

The local-to-global theorem of 2612.16305 concludes `dist ≤ poly(s)·ε`, a unique-decoding
statement, while all four production brackets start above Johnson. It needs connected
expanding links, but the fold incidence between `μ_n` and `μ_{n/2}` is a disjoint union of
2-stars, and an MDS code has no local views. The rigidity argument for MCA (three bad
scalars force a low-weight codeword) stops at `(1 − ρ)/3`, which is 0.167 at rate 1/2 against
a bracket starting at 0.3209. Short-arc non-Fourier bounds feed Kopparty–Tamo expansion only
for `L > n√(p/2)`, which is vacuous at prize shape.

[Lane 14, refuted routes 2 and 4, per-paper row 2612.16305](reports/lane-14.md)

## 2026-12-17 · Small-field accidents persist far past n², so no polynomial transfer threshold exists

**Evidence: probe-backed.** Lanes 12, 13, 17, 18.

Four lanes measured where characteristic-specific coincidences stop on small 2-power
domains. All find them far above `n²`.

- Lane 17: for one congruence, the last accident prime sits at 70% to 92% of the norm ceiling
  in `log p` (76,293,591,169 at `n = 64`, four-term). With two congruences on `μ_128` there are
  accidents at 6,700,417 and 65,456,257, about `10^4` times the counting scale.
- Lane 12: four-term relations on `μ_64` occur up to `p = 926,510,094,425,921`, and weight-{1,3}
  collisions up to 2,019,560,579,892,929.
- Lane 13: the `(6,6,6;7)` slot on `μ_20` reappears at `p = 401` after two empty primes. Floor
  triples on `μ_16` jump to 136 at `p = 337`.
- Lane 18: accidental order-3 failures on `μ_32` occur up to `p = 156,353`, and IL_3 fails mod
  `p` up to 32,257.

Closed: "away from 2" integral transfer of the split-pencil classification (lane 13), and
any `p > poly(n)` transfer of a characteristic-zero classification. Lane 17's extrapolation
that four-term accidents exist at `n = 2^30` far beyond `2^256` is heuristic.

[Lane 17 §3.1–3.2](reports/lane-17.md) ·
[Lane 12 summary item 4](reports/lane-12.md) ·
[Lane 13 §2.1, §4 item 8](reports/lane-13.md) ·
[Lane 18 §1.3](reports/lane-18.md) ·
[`s16_l17_psum_fibre_accidents.py`](../../../scripts/probes/s16_l17_psum_fibre_accidents.py) ·
[`s16_l17_odd_window_census.py`](../../../scripts/probes/s16_l17_odd_window_census.py) ·
[`s16_l12_spectrum_exceptional_primes.py`](../../../scripts/probes/s16_l12_spectrum_exceptional_primes.py) ·
[`s16_l13_syz_census.c`](../../../scripts/probes/s16_l13_syz_census.c) ·
[`s16_l18_mds3_psweep.py`](../../../scripts/probes/s16_l18_mds3_psweep.py)

## 2026-12-17 · Characteristic-zero failure sets are governed neither by pullbacks nor by symmetry

**Evidence: probe-backed.** Lanes 13, 18.

Lane 13's working conjecture was that every characteristic-zero middle-band syzygy triple is a
pullback. At `μ_24`, `d = 8`, 1680 triples partitioning `μ_24` have `δ₁ = 10` (gap 4), certified
in characteristic zero at 25 primes. None is a pullback, and 1056 have trivial dihedral
stabiliser. Lane 18's conjecture was that an order-3 higher-MDS failure on `μ_{2^ν}` is
stabilised by a dihedral element. Its classification adds a fourth torsion-coset family T,
`{c, cSU}, {cS, cU²}, {cS², −cU}`, whose generic member has trivial stabiliser: 96 of the 498
marked triples on `μ_16` lie in T only. Enumeration by isotypic components is therefore
closed in both settings.

[Lane 13 §2.1, §4 item 9](reports/lane-13.md) ·
[Lane 18 §1.2, §7 item 1](reports/lane-18.md) ·
[`s16_l13_char0_certificate.sh`](../../../scripts/probes/s16_l13_char0_certificate.sh) ·
[`s16_l13_syz_dump_dihedral.py`](../../../scripts/probes/s16_l13_syz_dump_dihedral.py) ·
[`s16_l18_polygon_concurrency.py`](../../../scripts/probes/s16_l18_polygon_concurrency.py)

## 2026-12-17 · Parity-corrected near-balance fails at the region level in every characteristic

**Evidence: Lean-proved.** Lane 13.

Pullback under `X ↦ X^m` multiplies the least syzygy degree and the generator gap by `m`,
over any field. Three independent cubics pulled back under `X ↦ X^4` therefore occupy the
middle band `(12, 12, 12; 16)` (gap 4, `ι = 2`). Over `F_193 ⊇ μ_64` an explicit triple of
divisors of `X^64 − 1` does so unconditionally. This extends D1 and D6 of the no-go map. It
concerns the region-level syzygy picture of the already-dead rate-1/2 strip route and says
nothing about realisability by an MCA stack.

[Lane 13 §1, §4 item 4](reports/lane-13.md) ·
[`_S16L13PullbackSyzygyGap`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L13PullbackSyzygyGap.lean)
(`minSyz_expand`, `pullback_gap_scaling`, `middle_band_occupant_193`)

## 2026-12-17 · No foldable domain escapes the rate-1/2 order-3 failure

**Evidence: Lean-proved.** Lane 18.

If a domain of size `n = 4d` is the union of four `d`-point fibres of a degree-`d`
polynomial, then `RS[domain, 2d]` has three codewords agreeing with one word on `3d`,
`3d − 1` and `3d − 1` points. That is a list-size-2 Singleton violation within relative
distance `1/4 + 1/n`. The in-tree coset counterexample to uniform MDS(3) on `μ_n` uses only
the fold map, not the group law. So no smooth or Dickson domain escapes it. Replacing `μ_n`
by a Dickson domain removes the multiplicative families P, M and T but keeps D and the fold
family (probe). The radius is below Johnson, so the failure is harmless for the prize budget.

[Lane 18 §3–4, §7 items 2 and 5](reports/lane-18.md) ·
[`_S16L18PolygonInvolution.fold_three_codewords`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L18PolygonInvolution.lean) ·
[`s16_l18_fold_family.py`](../../../scripts/probes/s16_l18_fold_family.py)

## 2026-12-17 · Random-puncturing capacity theorems transfer to full codes only vacuously

**Evidence: analysis only.** Lane 18.

A random-puncturing theorem with pool `S` (Alrabiah–Guruswami–Li, Theorem 1.1) would bound
the lists of every full code `RS[S, k]`. Its hypothesis forces `L/ε ≤ log₂(1/ρ)/10`. Beating
Johnson needs `L/ε ≳ 1/(2ρ)`. The transfer is correct and vacuous, and it cannot see
smoothness. The same obstruction applies to Zullo's Schwartz–Zippel on thin structured sets
(2612.18372). Lane 18 did not verify line by line that the AGL proof allows an arbitrary pool.

[Lane 18 §7 item 3, per-paper table](reports/lane-18.md)

## 2026-12-17 · Degeneration, Gröbner specialisation and trivariate interpolation stop at Johnson

**Evidence: analysis only.** Lane 13.

Nagata-style degeneration (2612.18883) runs the wrong way. The only family preserving
monomial spaces is `w ↦ s·w`, whose limit is the codeword configuration, which maximises the
interpolant space (closed form and inequality checked by probe). The transferred bound is the
trivial one. The Kudo–Yokoyama criterion (2611.39419) is vacuous for three binary forms: the
generic Hilbert function is the balance statement itself. Trivariate interpolation through
`(x, u₀, u₁)` with a Nagata-type plane condition reaches only radius `1 − ρ^{1/3}`, inside
Johnson. Intersection numbers on blown-up Hirzebruch surfaces reproduce the Johnson argument.

[Lane 13 §3, §4 items 1–3 and 7](reports/lane-13.md) ·
[`s16_l13_codeword_extremality.py`](../../../scripts/probes/s16_l13_codeword_extremality.py)

## 2026-12-17 · Uniform torsion-point counts and unlikely-intersection tools are vacuous at n = 2^30

**Evidence: analysis only.** Lane 17.

Laurent's theorem bounds torsion points independently of `n` only for a fixed variety in a
fixed torus. Prize-shaped systems live in tori of dimension proportional to `n`. The
Aliev–Smyth constant `c_1(w) = w^{(3/2)(2+w)5^w}` gives `c_1(2) = 2^150`, already above the
trivial `n^w` for every `w ≥ 2` at `n = 2^30` (statement read; proof not checked). Tate–Voloch,
Hrushovski and Pila–Zannier each need a separation uniform in the torsion order or a large
Galois orbit, and modulo `p` the orbit is `{±1}`. In characteristic zero the Aliev–Smyth input
is unnecessary: lane 17's `psumFiber_card_le_two_pow` discharges it with constant 1.

[Lane 17 §0 item 6, §4, §5 items 1, 3–4](reports/lane-17.md)

## 2026-12-17 · Averaging over primes stops at depth seven or eight

**Evidence: probe-backed.** Lane 20.

The sharp averaged resultant ledger is proved in Lean. Its exact depth ledger at `n = 2^30`
shows the proved count of exceptional primes becoming vacuous at depth 8 for `P = 2^158` (9,
10 and 11 at `P = 2^192, 2^224, 2^256`); depth 7 is marginal. One depth later, `T_s ≥ n^{2s}/p`
exceeds the decoder budget at every prime, so no upper bound on `T_s`, averaged or not, helps.
The ledger then needs the centred quantity `Σ_{b≠0} |η_b|^{2s}` with relative precision
`c_s·p/n^s`, which is the (C) core itself. Averaging loses exactly one depth against the
heuristic `n^{2s}/p`.

[Lane 20 §3](reports/lane-20.md) ·
[`s16_l20_depth_ledger.py`](../../../scripts/probes/s16_l20_depth_ledger.py)

## 2026-12-17 · Second moments, large sieves and lattice certificates do not go past the averaging depth

**Evidence: analysis only.** Lane 20.

The second moment over `p` at depth `s` is the first moment at depth `≤ 2s`, so the method is
self-similar. A box large sieve in dimension `2^29` has constant about `(4P²)^{n/2}` and cannot
see sparsity; with multiplicity weights its Schur test returns the first moment. A per-prime
"no short vector of prescribed shape" property is false at every prime `p < 2^164` from depth
six (pigeonhole on `C(2^29, 6) ≈ 2^164.5` subsets), so `E_6(p) ≥ 1` at both designated primes.
LLL and transference cannot separate `ℓ¹`-norm 10 from 12, and they do not count. An exact
`T3` certificate exists in principle but costs a sort of `2^60` elements. The tower sieve fails
because safety does not descend from a quotient.

[Lane 20 §5, §6.2](reports/lane-20.md)

## 2026-12-17 · A true base-field wall does not pin δ* for extension codes

**Evidence: Lean-proved.** Lane 21.

At `F_{3·2^30+1}` (index 3) the repository's wall `WallHolds μ_{2^30}` holds for every depth
(`dcEnergyBound_constIndex_le_four`, any subgroup of index 2 to 4 of a field with `q ≥ 16`).
Yet over `F = F_{(3·2^30+1)^6}`, with the same base-field domain, `2^-128 < ε_MCA` already at
503,054,336 / 776,470,528 / 919,601,152 / 993,787,904 errors at rates 1/2, 1/4, 1/8, 1/16. That
is 17.04M / 16.25M / 7.34M / 6.55M below the field-generic Lean ceilings. So the idea that the
base-field Gauss-sum bound improves extension-field `δ*` is refuted: for extension codes the
base list size governs, not the character sums. None of this concerns the prime fields of the
bracket table.

[Lane 21 headline items 2, 4–5, §8.2–8.3](reports/lane-21.md) ·
[`_S16L21ConstantIndexWall.dcEnergyBound_constIndex_le_four`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L21ConstantIndexWall.lean) ·
[`_S16L21PoleLineCeiling`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L21PoleLineCeiling.lean)
(`epsMCA_pole_ceiling_p0_sextic`, `…_quarter`, `…_eighth`, `…_sixteenth`)

## 2026-12-17 · Base-valued lines cannot attack an extension code beyond |K| scalars

**Evidence: Lean-proved.** Lane 21.

For any field extension `K → F`, a scalar `γ ∉ K` at which a base-valued line is close forces
joint agreement. Every base-valued line therefore has at most `|K|` MCA-bad scalars. The
subgroup-sumset, KKH26 and Kambiré monomial lines are base-valued. In this setting they are
capped at `p`, which at Goldilocks³ is below the budget `2^64`. They are not the worst case for
extension codes. The pole line (CS25 Theorem 3), which exports a base list through a pole
`a ∉ K`, is.

[Lane 21 §3](reports/lane-21.md) ·
[`_S16L21ExtensionFieldBaseDomain`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L21ExtensionFieldBaseDomain.lean)
(`jointly_agree_of_not_mem_range`, `card_bad_scalars_le`)

## 2026-12-17 · The classical Gauss-sum bound is vacuous for μ_{2^30} in Goldilocks

**Evidence: probe-backed.** Lane 21.

The lane brief assumed that inside a 64-bit base field the subgroup is thick enough for
`|η| ≤ √p` to help. At Goldilocks `n = 2^30 = p^{0.47} < √p = 2^32`, so the bound is vacuous.
It equals the trivial bound even at `n = 2^32`. The claim holds for BabyBear (`n = 2^27`,
index 15) and for `3·2^30 + 1` (index 3) only.

[Lane 21 §1 "The two facts, checked", §2 table](reports/lane-21.md) ·
[`s16_l21_extension_brackets.py`](../../../scripts/probes/s16_l21_extension_brackets.py)

## 2026-12-17 · Collaborative-decoding failure counts do not bound bad scalars (no-go map S5 closed)

**Evidence: probe-backed.** Lane 23.

The no-go map's suggestion S5 said that the MCA rank test is "the same linear algebra" as the
failure of syndrome-based collaborative decoding. It is the same linear system, read as a
pencil instead of a stack. Decoder failure is `dim ker [A; B] ≥ 2`. Badness of `z` is a split
locator in `ker(A + zB)` outside the stacked kernel. Neither implies the other. At `μ_8`,
`k = 2`, `e = 3`, the four witnesses are:

| error pattern | stacked nullity | bad scalars |
|---|---:|---:|
| rank-one burst error | 3 | 1 |
| decoder succeeds | 1 | 4 |
| decoder ambiguous (Möbius) | 2 | 3–4 |
| two heads | 2 | 8 |

The decoding literature bounds failures on average over error values at a fixed support. The
budget counts scalars for one worst-case pair. For two rows in `r/2 < t ≤ 2r/3` the ambiguity
count does not depend on the evaluation points. The only worst-case content is the guaranteed
radius `2e < r` (`keySol_cross`). There the tree already has `e + 1`, 76M to 357M errors below
every lower endpoint. Beyond it the problem is the July Kronecker-pencil scroll, that is the
June ledger's "reduces to GG25 curve-degree". No endpoint moves. Lane 23 asks that the no-go
map §6.2 row read: "Analysed 2026-12-17 (lane 23): average-case only; worst-case content
coincides with the head calculus and the Kronecker-pencil note."

[Lane 23 §0, §1.4, §2, §5](reports/lane-23.md) ·
[`_S16L23CollaborativeDictionary`](../../../ArkLib/Research/ProximityGap/Frontier/_S16L23CollaborativeDictionary.lean)
(`mcaEvent_iff_fold_not_joint`, `keySol_cross`, `direction_of_solution`) ·
[`s16_l23_cd_dictionary.py`](../../../scripts/probes/s16_l23_cd_dictionary.py) ·
[`s16_l23_cd_cells.c`](../../../scripts/probes/s16_l23_cd_cells.c)

## 2026-12-17 · Spectrum, Hermite and point-count tools cannot decide PhiWindowInjective at 2^30

**Evidence: analysis only.** Lane 12.

The exact-spectrum toolkit of 2611.26174 transfers only a field-independent power-sum identity
that fixes two moments of the Phi table. Deciding injectivity needs all `n/2` power sums, the
discriminant of a degree-`2^29` integer polynomial. The point-count form is a variety of
degree about `2^128`, where the Weil error exceeds the main term. Hermite's criterion (as in
2612.21297) characterises permutations of the whole field, not injectivity on a subset. A
kernel proof at `n = 2^30` would need a sorting certificate of about 1.8 GB. The exact fourth
moment `E2 = 3n² − 3n` gives no Gauss-period bound, since `(3np)^{1/4} > n` when
`n < p^{1/4}`. The triorthogonality sumset criterion (2610.08012) is character orthogonality
for RS on `μ_n`. The question was decided by direct computation instead (see LEDGER.md).

[Lane 12, per-paper table, "Refuted or closed routes" 1–4 and 6](reports/lane-12.md)
