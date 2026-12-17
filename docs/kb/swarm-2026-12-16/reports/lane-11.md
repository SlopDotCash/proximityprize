STATUS: EXHAUSTED

# Lane 11 — low moments, multiplicative chaos, branching structure along the 2-power tower

Branch `claude/pp1216-l11-low-moments-chaos`. Target (C). Nothing here closes or narrows a
production statement. The lane produced: an exact cross-level recursion for the period tower
(new in this tree, kernel-checked), a kernel-checked lower bound at the square-root scale on
every short progression of dilates, a kernel-checked low-moment/kurtosis dichotomy, four
reproducible probes, and a no-go for the branching/low-moment programme with the obstruction
stated as reusable lemmas. A second pass (§8) adds a kernel-checked no-go for any
recursion-only barrier (local optimality and a saturated model of the identity package),
the telescoped sibling exponential-moment statement with a conditional maximum bound, and
probes that fit the second-order coefficient of the maximum over the whole recorded sweep.

**Evidence labels.** [Lean] = kernel-checked here, axioms `propext, Classical.choice,
Quot.sound`. [probe] = reproducible script with recorded output under `scripts/probes/`
(double-precision periods unless marked exact). [analysis] = written argument, not
formalised. [external] = result of another paper or of the literature, not checked here.

Notation: `μ_n ⊂ F_p^×`, `n = 2^k`, `d = (p-1)/n`, `η_b = Σ_{x∈μ_n} e_p(bx)`,
`M = max_{b≠0} |η_b|`, `β = log p / log n`.

## 1. Answer to the brief

1. **Exact recursion along the tower [Lean].** For `H = μ_m`, `ζ` a
   generator of `μ_{2m}`, children `A = η^{(m)}_b`, `B = η^{(m)}_{bζ}`, parent
   `P_b = η^{(2m)}_b = A + B`, quadratic twist `D_b = A − B`:
   `A·B = ½ Σ_{u∈μ_m} P_{b(1+ζu)}`, hence `D_b² = P_b² − 2 Σ_{u∈μ_m} P_{b(1+ζu)}`, and `A`, `B`
   are the two roots of `2X² − 2P_b X + Σ_{u∈μ_m} P_{b(1+ζu)}`. The level-`m` family is
   determined by the level-`2m` family up to the order of the two roots of each quadratic
   (Gauss's construction by successive quadratics; the "up to order" step is a one-line
   consequence of `child_quadratic`, not stated separately in Lean). Also
   `|A|² + |B|² = Σ_{u∈μ_m} P_{b(1−u)}` (conditional second moment of the Haar martingale
   on the coset tree). [analysis, repo search] The tree already had the sum of the
   children, the parallelogram law and the same-level square recursion; the product
   identity is the missing cross-level statement.
2. **The tree is not a branching random walk; the data match a random-energy model.** The
   Haar-martingale increment from level `2^j n` to `2^{j−1} n` carries the fraction `2^{−j}`
   of the leaf variance, in aggregate over `b` ([Lean, in tree]: twisted and untwisted
   second moments are equal, `_DyadicParallelogramInvariant.twisted_secondMoment_eq`).
   [external, quoted from memory, not checked] For *Gaussian* tree fields (Derrida's GREM;
   Bovier–Kurkova; Fang–Zeitouni for increasing variance) a cumulative variance that is
   convex in the depth puts the maximum, including its second-order term, in the class of
   independent leaves. The period field is not Gaussian, so for it this is a heuristic,
   tested by probe: [probe] (`s16_l11_brw_rem`, 1,464 primes with `n ≥ 64`, `β` from 2 to 5): the
   statistic `u = 2d·P(S > M)` (`S` the sum of `n/2` independent `2cos`) has mean
   `1.021 ± 0.026`, mean log `−0.561` (Exp(1): `1`, `−0.577`), pooled KS `p = 0.45`. A
   log-correlated field would have `u` larger by a factor about `log d` (6 to 17 here). The
   sibling of the maximising leaf is `N(0,1)` (mean `0.03 ± 0.03`, sd `1.02`); for the 652
   tower primes the level-`j` ancestor of the maximum, minus the maximum, is `N(0,(2^j−1)n)`
   at every `j ≤ 8` (pooled means within `0.06`, standard error `0.04`; sd `0.99–1.05`,
   re-pooled in the second pass), which is the REM position; extremes do not cluster (384
   close pairs among the 64 largest leaves against 371 expected); and the conditional
   variance below a level-`j` node is `0.95–1.02` of the independent value in all 147
   (cell, level) pairs with `n ≥ 64` (the `n = 16` cells go down to `0.93`). Second pass
   (§8.2): the fitted second-order coefficient of the maximum is `0.508 ± 0.014` (REM `1/2`,
   BRW `3/2`). None of this is a theorem about the period family.
3. **One-sided barrier estimate [Lean] and why it does not iterate [Lean].**
   `‖A‖ ≤ (‖P_b‖ + √(‖P_b‖² + 2‖Σ_{u∈μ_m} P_{b(1+ζu)}‖))/2`. For real periods the right side,
   with the sign kept, *equals* `max(|A|,|B|)`, and its only input beyond the parent sup is
   identically `2AB`. Feeding the target sizes `|P| ≤ √(2X)`, `|AB| ≤ X` returns
   `((√2+√6)/2)√X` (`barrier_inflation`); the first pass proved only this upper bound, the
   second pass proves it is attained (`barrier_inflation_attained`) and, more strongly, that
   no local step from parent-level norms can lower the absolute bound at all, for any
   product bound (§8.1).
4. **Multiplicative-energy criterion (2608.15807 / Soundararajan–Xu) for `μ_n`.** The
   additive analogue of condition (2) is `N4 := E_+(μ_n) − (3n² − 3n) = o(n²)` [analysis;
   the paper's criterion is unverified external]. [probe] Values from the double-precision
   fourth moment, rounded to the nearest integer (not exact arithmetic):
   `N4 = 24n × (number of orbits)` in every instance, orbit
   count Poisson with mean `≈ n³/(24p)`; total `N4` over all sampled primes is `0.80–1.00`
   of the prediction `(n⁴ − 3n² + 3n)/p`; `N4 = 0` exactly for all 759 sampled primes with
   `β ≥ 3.2`. So the criterion holds heuristically iff `p ≫ n²` [analysis: `N4 ≈ n⁴/p`],
   and in every probe instance; zero excess for most primes once `p ≫ n³` [probe]. What is
   *proved* for a named prime is only `E_+ ≤ 53 n^{5/2}` ([Lean, in tree]
   `HeathBrownKonyaginStepanov`), so condition (2) is open at production; it is the
   depth-two rung (`PeriodKurtosisBound`). For almost all primes the exact
   characteristic-zero energy is already in tree (`_FS10ExactEnergyAlmostAllPrimes`, with
   an explicit exceptional-set cap). Condition (3)
   (no single prime carries a positive share) has the tower analogue "no level carries a
   positive share of the variance", which is false: the last level carries exactly half
   (in aggregate over `b`, [Lean, in tree]). The martingale CLT behind the criterion
   therefore has no analogue along the tower [analysis].
5. **Can low moments control the max?** No, in three independent ways: (a) Markov over `d`
   dilates worsens as the moment order drops ([Lean, in tree]
   `_DoorIVFractionalMomentNoMaxGain`); (b) the tower gives no conditioning gain (item 2
   [probe], §8.1 [Lean]); (c) the one inequality in which a first moment bounds a sup — on
   the dual side, `sup_b |#(bμ_n ∩ [1,t]) − nt/(p−1)| ≤ E_{χ ⊥ μ_n} |Σ_{m≤t} χ(m)|`
   [analysis: Fourier duality plus the triangle inequality; not formalised] — is where
   Harper's method lives, and it loses the full factor `√d`: [probe] `s16_l11_dual_l1` measures
   `E|S_χ| ≈ 0.67–0.83 √t` against a true sup of `2.5–8 × √(nt/p)` (rows with `nt/p ≥ 1`;
   the first-moment bound is 10 to 210 times the truth there); the first moment is
   pinned from below at `√t` up to constants by Hölder when the kurtosis is bounded
   ([Lean] `l1_floor_of_kurtosis`; bounded kurtosis of the character sums is itself an
   input), so a Harper-type gain `(log log)^{−1/4}` [external] is the most this route can
   give [analysis]. The low-moment question itself is the depth-two rung: bounded kurtosis
   ⇒ `E|η| ≥ √(n/κ)` ([Lean], §2).

## 2. Kernel-checked results (all `[propext, Classical.choice, Quot.sound]`, unconditional)

`ArkLib/Research/ProximityGap/Frontier/_S16L11TowerQuadraticRecursion.lean`
(any finite multiplicative subgroup `H` of any commutative ring, any additive character into
any commutative ring; `ζ * ζ ∈ H` where stated):

| theorem | statement |
|---|---|
| `subgroupSum_mul` | `S_b · S_c = Σ_{u∈H} S_{b+cu}` |
| `sibling_mul_eq_sum_child` | `S_b · S_{bζ} = Σ_{u∈H} S_{b(1+ζu)}` |
| `sum_parent_shifted_coset` | `Σ_{u∈H} P_{b(1+ζu)} = 2 · S_b · S_{bζ}` |
| `twist_sq_eq_parent` | `(S_b − S_{bζ})² = P_b² − 2 Σ_{u∈H} P_{b(1+ζu)}` |
| `child_quadratic`, `child_quadratic'` | both children are roots of `2X² − 2P_bX + Σ_{u∈H} P_{b(1+ζu)}` |
| `sibling_meanSq_eq_parent` | `S_bS_{−b} + S_{bζ}S_{−bζ} = Σ_{u∈H} P_{b(1−u)}` |
| `parentSum_eq_union` | `P_b` is the period of `H ∪ ζH` |
| `norm_child_le_parent_barrier` | over `ℂ`: `‖S_b‖ ≤ (‖P_b‖ + √(‖P_b‖² + 2‖Σ_{u∈H} P_{b(1+ζu)}‖))/2` |
| `max_abs_eq_half_parallelogram`, `barrier_tight` | for real `a,b`: `(|a+b| + √((a+b)² − 4ab))/2 = max(|a|,|b|)` |
| `barrier_inflation`, `inflation_factor_gt` | `|a+b| ≤ √(2X)`, `|ab| ≤ X` ⇒ `max(|a|,|b|) ≤ ((√2+√6)/2)√X`, and `(√2+√6)/2 > 19/10` |

`ArkLib/Research/ProximityGap/Frontier/_S16L11DilateProgressionOmega.lean`
(any finite commutative ring `F`, any `ψ : AddChar F ℂ`, any finite `D ⊆ F`, `n = |D|`):

| theorem | statement |
|---|---|
| `kernel_identity` | `Σ_{x,y∈D} |Σ_{i<K} ψ(ib(x−y))|² = Σ_{i,j<K} |η((i−j)b)|²` |
| `exists_large_period_in_progression` | for all `b`, `K ≥ 2`: `∃ 0<k<K`, `n(K−n) ≤ (K−1)|η(kb)|²` |
| `exists_period_sq_ge_half` | `n ≥ 1`, `K ≥ 2n` ⇒ `∃ 0<k<K`, `|η(kb)|² ≥ n/2` |

This is a lower bound: among the first `2n` nonzero multiples of any frequency there is a
period of modulus `≥ √(n/2)`. It holds at production parameters but bounds nothing from
above.

`ArkLib/Research/ProximityGap/Frontier/_S16L11LowMomentKurtosis.lean` (any real finite family):

| theorem | statement |
|---|---|
| `sum_sq_cube_le` | `(Σa²)³ ≤ (Σ|a|)² · Σa⁴` |
| `l1_floor_of_kurtosis` | `N·Σa⁴ ≤ κ(Σa²)²` ⇒ `N·Σa² ≤ κ(Σ|a|)²` |
| `kurtosis_le_of_sup` | `|a_i| ≤ M` ⇒ `Σa⁴ ≤ M²·Σa²` |

## 3. Probes (`scripts/probes/`, outputs `_out_s16_l11_*.txt`)

| script | what it checks | result |
|---|---|---|
| `s16_l11_tower_recursion.py` | the five identities of §2 in the group ring `ℤ[F_p]`, exact integers, 21 instances `(p,m)`, `m ≤ 64`, `p ≤ 19073` | all exact |
| `s16_l11_brw_rem.py full` | max law, moment ladder, tree statistics; `n ∈ {16,64,256,1024,4096}`, `p` from `2^8` to `2^32`, 2,124 primes, generic and tower (`2^8 n ∣ p−1`) | §1 items 2, 4; pooled in `s16_l11_brw_rem_pool.py` |
| `s16_l11_brw_rem.py small / cluster / fermat / recheck` | `n = 16, 32` with the tail by Fourier inversion; clustering of extremes; `p = 65537`; independent re-sample of one cell | see caveats |
| `s16_l11_sibling_mgf.py drift / extend / mgf` (second pass) | second-order coefficient of the maximum over the recorded sweep; 210 new primes up to `β = 5.33` and new `n`; per-level sibling exponential-moment ratios and the telescoping identity | §8.2, §8.3 |
| `s16_l11_dual_l1.py` | prefix-deviation sup against the first moment of character sums over the `d` characters trivial on `μ_n`; exact counts, FFT checked by Parseval | §1 item 5(c) |

Periods are double-precision sums of `n/2` cosines; the exact identities `Σ_i η_i = −1` and
`Σ_i η_i² = p − n` are asserted per prime. The reference tail is a saddlepoint formula
validated in the script against Fourier inversion (4 digits at `n = 64`, 5 at `n = 256`).

Low moments: `E|η|^{2q}/n^q` agrees with the independent-cosine model to 4–5 digits at the
largest `p` of each `n` (`q = 1/2`, `n = 256`, `p ≈ 2^32`: `0.79828` measured, `0.79827`
model, `0.79788` Gaussian), to 2–3 digits at the smallest. No better-than-square-root
cancellation is seen in any probed instance.

Moment ladder: `z_r` (deviation of the DC-subtracted `2r`-th moment from the independent
model, in units of independent sampling noise), `r = 2..5`, 35 cells with `n ≥ 64`: cell
means lie in `[−0.42, 0.53]`. For `r = 2` the spread across primes is below the independent
value in 34 of 35 cells (typically `0.3–0.5`, the Poisson orbit noise `√(24/96)`). For
`r ≥ 3` the spread is heavy-tailed: most primes sit well inside `±1`, and the rare primes
that carry an accidental short relation orbit are far out (largest `|z_5| = 25`; e.g.
`p = 1077657601`, `n = 64`: `N4 = 0`, `z_3 = 8.1`, `M = 5.65√n`). No systematic excess over
the Wick value was seen at any depth probed.

## 4. Per-paper table

| paper | mechanism | in-repo object | what was tried | outcome |
|---|---|---|---|---|
| 2608.15807 (unverified external; only the statement of its Lemma 4.10 was read closely) | energy criterion + largest-prime-factor condition ⇒ Gaussian limit; near-interval sets inherit Harper's cancellation | additive energy `E_+(μ_n)`; `PeriodKurtosisBound`; tower filtration | exact `N4` by probe over the `p`-sweep; analogue of each condition; Hölder dichotomy in Lean | condition (2) = depth-two rung, true in probe iff `p ≫ n²`, open at production; condition (3) fails for the tower (half the variance in one level); `_S16L11LowMomentKurtosis.lean` |
| 2611.05492 (unverified external; abstract and introduction read) | low moments via comparison with a critical multiplicative chaos; random-walk barrier argument at `q = 1/2` | Haar martingale on the coset tree | variance profile along the tower; BRW-vs-REM test of the maximum, its second-order term, path and clustering | the chaos needs constant variance per scale (Mertens); the tower has geometric variance per level; data consistent with REM, not BRW (fitted second-order coefficient `0.508 ± 0.014`, §8.2), not a theorem; `s16_l11_brw_rem.py`, `s16_l11_sibling_mgf.py` |
| 2609.15937 (unverified external; abstract and introduction read) | derandomisation: low moments of a deterministic family from second-moment orthogonality on short sums | the `d` characters trivial on `μ_n`, character sums `S_χ(t)`, prefix deviations of `bμ_n` | exact duality prefix deviation = Fourier transform of `χ ↦ S_χ(t)`; sup ≤ first moment; measured both | first moment shows the Harper drop (`L1/L2` from `0.795` to `0.75`, symmetric under `t ↔ p/t`), but the sup bound loses `√d`; `s16_l11_dual_l1.py` |
| 2508.18394 (proof of its Theorem 8 read and checked: it is the large sieve applied to the short-interval sum) | large sieve as a lower bound for short-interval mean squares | period family on a progression of dilates; `FejerPeriodAlignment`; `_G80QSmallDifferencePairForm` | finite-field version with the Fejér kernel; formalised | `_S16L11DilateProgressionOmega.lean`: square-root scale attained in every progression of `2n` dilates, unconditional |
| 2611.18825 (unverified external; abstract, hypotheses and theorem statements read) | ratios conjectures ⇒ binary additive problems with power saving; Sawin's function-field estimates | — | looked for a ratio-type average whose truth would imply a period bound | none: moments of periods are moments of Jacobi sums (complete sums), not ratios of `L`-functions; the incomplete-sum face (prefix counts) would need a ratios statement for the thin family of order-`d` characters, which is stronger than and not implied by anything available; no artifact |

## 5. Refuted routes, with the obstruction

1. **Branching-random-walk / log-correlated structure on the coset tree** (refuted as a
   model of the data in the probed range, not as a mathematical statement). Obstruction:
   geometric variance profile (exact in aggregate, [Lean, in tree]) ⇒ REM class for
   Gaussian tree fields [external]. Evidence [probe]: `u ~ Exp(1)` over 1,464 primes; fitted
   second-order coefficient `0.508 ± 0.014` against `3/2` for BRW (§8.2); no path, sibling
   or clustering signature. Consistent with the earlier in-tree verdicts
   (`_AvMC1_ChaosLogDecorrelation`, `MATCHING-MATH` note), now with the reference law exact,
   `n` up to 4096 and a `p`-sweep.
2. **Tower barrier recursion** [Lean]. Obstruction: `barrier_tight` (the estimate is an
   identity), `sum_parent_shifted_coset` (its input is the sibling product),
   `barrier_inflation` with `barrier_inflation_attained` (constant ×1.93 per level, sharp),
   and from the second pass `barrier_optimal` / `iterated_local_bound_ge` (no local step
   from parent-level norms lowers the absolute bound, for any product bound) and
   `saturated_model` (the whole identity package holds in a model where every level is
   saturated at a nonzero frequency). The tower transports the wall without loss and
   without gain.
3. **Low moments ⇒ sup.** Obstructions: the in-tree antitone envelope lemma; on the dual
   side the triangle inequality loses `√d` and `l1_floor_of_kurtosis` pins the first moment
   at the square-root scale whenever the kurtosis is bounded.
4. **Soundararajan–Xu-type CLT along the tower.** Obstruction: half of the variance sits in
   the last martingale increment (in-tree `twisted_secondMoment_eq`).
5. **Matching lower bound at the true order by moments.** The Wick floor gives
   `M² ≥ ((2r−1)!!)^{1/r} n (1 − o(1))` only while `n^r/(2r−1)!! ≲ p`, i.e. `r ≲ β`: this
   yields `M ≳ √(2βn/e)`, without the `√(log n)`. Beyond that depth the lower bound needs
   the same DC-subtracted information as the upper bound. (Written argument, not
   formalised.)

## 6. Caveats (small-field discipline)

- `n = 16` and `n = 32` are in a different regime: for `n = 16` no nontrivial 4-term relation
  exists at any sampled prime `p ≥ 2^8` (norms are too small), the periods are a rigid
  lattice orbit, and `u` is more concentrated than Exp(1) (mean `≈ 0.8`, KS rejects; tail
  computed by Fourier inversion). Conclusions are drawn only from `n ≥ 64`, where relations
  occur at the random rate, as at production (`p ≪ e^{cn}`).
- The probes reach `log₂ d ≤ 26` and `β ≤ 5.33` (second pass); production has `log₂ d`
  between about 100 and 225. No drift in `p` was seen at fixed `n` (fitted slope of `log u`
  on `log log d`: `0.105 ± 0.112`, REM `0`, BRW `1`), but this is evidence about the model,
  not a bound.
- Structured primes: at `p = 65537`, `n = 64` (`2 ∈ μ_n`) the maximum is `5.45√n` against a
  typical `3.4√n` (`u ≈ 0`), with 5 relation orbits against `0.17` expected: `μ_n` contains
  `±2^{j/2}` and about `2 log₂ p` terms add coherently. [analysis] The effect is `O(log p)`
  in absolute size and matters only for `n ≲ (log p)²`.
- One cell of the full run (`n = 64`, tower, `p ≈ 2^30`) had KS `p = 0.003` among 35 cells.
  The `recheck` mode re-samples it on the next 120 primes of the same progression: mean
  `u = 0.948`, KS `p = 0.93`. The first sample contains the short-relation prime quoted in
  §3; the deviation is a multiple-testing fluctuation.

## 7. Open leads, ranked by honest estimate of value for (C) (updated in the second pass)

1. **The deep rung, in any of its equivalent forms.** The second pass shows that every
   tower-side reformulation reduces to it: the leaf exponential moment at the saddle rate
   `λ_c ≈ √(2 log d / n)` with budget `d^{o(1)}` (equivalently, by `telescoping`,
   `SiblingMGFFactorization` with the weighted budget), or the DC-subtracted moments at
   depth `r ≍ log d`. Its first open rung is the **depth-two rung** for a named prime
   (`E_+(μ_n) = 3n²(1+o(1))`, `p ≥ n⁴`): exact content of the energy criterion and, by
   `l1_floor_of_kurtosis`, equivalent in strength to "the first moment is at the
   square-root scale". True with zero excess in every probe instance with `β ≥ 3.2`; known
   for a named prime only at `n^{5/2}`; known for almost all primes
   (`_FS10ExactEnergyAlmostAllPrimes`). A proof for a named prime and 2-power `n` would be
   new mathematics; no route found here.
2. **A Harper-type theorem for the thin family** `{χ : χ|μ_n = 1}` on `t ≤ √(p/2)`, where
   orthogonality is exact (G99 containment): plausible and probably provable with the
   derandomisation of 2609.15937, and the probe shows the effect. Its value for (C) is low:
   it improves the dual first-moment bound by `(log log t)^{1/4}` against a deficit of `√d`.
3. **Lower-bound side.** Upgrade `exists_period_sq_ge_half` from `√(n/2)` on progressions of
   length `2n` to `c√(n log K)` on progressions of length `K = n^C`. Needs the off-diagonal
   of the Fejér kernel, i.e. the small-difference pair count (the open G80Q object), with
   the opposite sign of what the upper bound needs.
4. **Rigidity of the fourth power sum.** The DC-subtracted fourth moment fluctuates less
   across primes than independent sampling would (`z_2` sd `≈ 0.5 = √(24/96)`: it is an
   integer relation count, `24n ×` a Poisson orbit count). Whether the deeper power sums
   are governed by a comparably simple orbit process is not known; no proof idea.

Closed in the second pass (no longer leads): a one-sided barrier from the tower recursion
(§8.1, no-go proved); a sibling-independence statement weaker than the leaf statement
(§8.3, the telescoping identity shows there is none).

## 8. Second pass (2026-12-17)

### 8.0 Recompilation and audit

All three first-pass files recompile under `scripts/pg-iterate.sh` with no warnings and no
errors (the deprecation the first worker was fixing is already gone at `5a9a4c688c`: the
file uses `pow_le_pow_left₀`); every `#print axioms` line reports
`[propext, Classical.choice, Quot.sound]`. The report was audited against the Lean and the
recorded probe outputs; corrections: evidence labels added throughout; ancestor-residual
sd range `0.98–1.04` → `0.99–1.05` (re-pooled); the variance-ratio range holds for the 147
pairs with `n ≥ 64` only; the GREM/REM statement is an external result for Gaussian fields
and only a heuristic for the period field; `barrier_inflation` was an upper bound only
(its sharpness is now proved); "REM confirmed" → "consistent with REM in the probed range";
the low-moment agreement is 4–5 digits only at the largest `p`; `N4` values come from a
rounded double-precision moment, not exact arithmetic; the dual-side inequality is a
written argument, not Lean.

### 8.1 Question (a): a recursion-only barrier — no-go, proved [Lean]

`ArkLib/Research/ProximityGap/Frontier/_S16L11TowerBarrierNoGo.lean` (commit `b7b6698545`):

| theorem | statement |
|---|---|
| `child_worst_case` | `∀ s X ≥ 0, ∃ a b ∈ ℝ`, `a+b = s`, `ab = −X`, `max(|a|,|b|) = (s+√(s²+4X))/2` |
| `barrier_ge_parent` | `X ≥ 0 ⇒ s ≤ (s+√(s²+4X))/2` |
| `barrier_optimal` | any `B` valid for all real pairs with `|a+b| ≤ s`, `|ab| ≤ X` has `B ≥ (s+√(s²+4X))/2 ≥ s` |
| `iterated_local_bound_ge` | if each `B(j+1)` is a valid local bound from `(B j, X j)`, `X j ≥ 0`, then `B j ≥ B 0` for all `j` |
| `relative_constant_inflates` | parent bound `c√(2m)` ⇒ any local child bound `B ≥ √2·c√m > c√m`, for every product bound `X ≥ 0` |
| `barrier_inflation_attained` | the `(√2+√6)/2` of `barrier_inflation` is attained |
| `exists_ne_zero_trace_eq_zero` | `∃ b ≠ 0` in `GaloisField p 2` with `Tr_{F_{p²}/F_p}(b) = 0` |
| `subgroupSum_traceChar_eq_card` | for the trace character, every subgroup `H₀ ⊆ F_p` has `S_b = |H₀|` at such `b` |
| `saturated_model` | for every prime `p`: the trace character of `F_{p²}` is primitive, and one `b ≠ 0` has, for every multiplicative subgroup `H₀ ⊆ F_p` (all tower levels at once), `IsMulSubgroup` image of the same size, `S_b = |H₀|`, and parent period `2|H₀|` for every tower step `ζ₀`, `ζ₀² ∈ H₀` |

All `[propext, Classical.choice, Quot.sound]`, unconditional.

Reading. (i) Local: a downward step that sees only parent-level norms (the parent sup and
any bound on the sibling product, equivalently on the shifted-coset sum) can never return
a smaller absolute bound for the children than it was given for the parent, so in
square-root units the constant grows by at least `√2` per level; the first-pass inflation
`1.93` is the value at the target product size and is sharp. (ii) Global: the identity
package of `_S16L11TowerQuadraticRecursion` is proved for every commutative ring, finite
multiplicative subgroup and additive character; `saturated_model` gives a field, a
primitive character and `b ≠ 0` where every level of the tower is saturated
(`|S_b| = |H|`), so no argument whose only inputs are those identities, the subgroup/tower
hypotheses, primitivity of `ψ` and `b ≠ 0` can bound `max_{b≠0}|S_b|` below the trivial
bound [analysis: this meta-statement is the reading of the theorem, not itself
formalised]. A working argument must use a property that separates `F_p` from a
trace-zero line of `F_{p²}` (prime field: `bH ⊄ ker ψ` for `b ≠ 0`; quantitatively a
Gauss-sum/Weil or relation-count input).

### 8.2 Question (b): the BRW / REM prediction under a `p`-sweep [probe]

`scripts/probes/s16_l11_sibling_mgf.py`, output `_out_s16_l11_sibling_mgf_{drift,extend,mgf}.txt`.

*Second-order term.* For `N` variables of variance `σ²`, `M = σ(√(2L) − κ log L/√(2L) +
O(1/√L))`, `L = log N`, with `κ = 1/2` for independent leaves (REM) and `κ = 3/2` for a
branching random walk / log-correlated field (Bramson) [external, standard]. The statistic
`u = 2dG(M)` contains the exact REM law, so `log u = −γ + (κ − ½) log L + O(1)` per prime.
Least squares over the 1,464 recorded rows with `n ≥ 64` (`log₂ d` from 6 to 24, `β` from 2
to 5): **`κ̂ = 0.508 ± 0.014`**; slope of `log u` on `log log d` with a free intercept per
`n`: `0.105 ± 0.112` (REM `0`, BRW `1`). By `β` bin, mean `u`: `0.98, 1.04, 0.97, 1.12`
(`β` in `[1.5,2.5), [2.5,3.5), [3.5,4.5), [4.5,6)`; KS `p = 0.95, 0.94, 0.51, 0.04`).

*Extension of the sweep* (`extend` mode, 210 new primes in `[3·2^30, 2^32)`): `n = 64` at
`β = 5.33` (`log₂ d ≈ 25.6`, generic 60 primes and tower `2^8 n | p−1` 40 primes) and three
values of `n` not in the first pass, `n = 128, 512, 2048, 8192` (`β` from `4.6` down to
`2.4`). Cell means of `u`: `1.06, 0.82, 0.95, 0.88, 1.24, 0.82`, KS `p` from `0.23` to
`0.88`. Pooled: `N = 210`, mean `u = 0.970 ± 0.060`, KS `p = 0.54`, mean `log u = −0.53`
(Exp(1): `−0.58`), **`κ̂ = 0.518 ± 0.032`**. Low moments match the independent-cosine model
to 4–5 digits in every new cell; ancestor-of-maximum residuals and sibling statistics are
at their independent values; no extreme pair shares a probed ancestor (0 observed in all
cells against `0.03–1.4` expected).

Verdict [probe]: the REM prediction for the maximum, including the second-order term,
matches exact-law data over `log₂ d` from 6 to 26 and `β` from 2 to 5.33 with no drift;
the BRW prediction (`κ = 3/2`) is excluded by more than 30 standard errors in this range.
This says nothing about `log₂ d ≈ 100–225` beyond the absence of a trend.

### 8.3 Question (b): which independence statement would make it a theorem

[Lean] `ArkLib/Research/ProximityGap/Frontier/_S16L11SiblingMGFTelescoping.lean`
(commit `425f634e6b`):

| theorem | statement | status |
|---|---|---|
| `telescoping` | positive `Z`: `Z k = Z 0^(2^k) · ∏_{j<k} (Z(j+1)/Z j²)^(2^(k−1−j))` | unconditional |
| `card_le_mgf` | `#{i : x ≤ t_i}·e^{λx} ≤ Σ_i e^{λ t_i}`, `λ ≥ 0` | unconditional |
| `forall_lt_of_mgf_lt` | `Σ_i e^{λ t_i} < e^{λx}` ⇒ all `t_i < x` | unconditional |
| `max_lt_of_siblingFactorization` | leaf sum `= |s|·Z k`, `SiblingMGFFactorization Z k ε`, budget `|s|·Z 0^(2^k)·∏(1+ε_j)^(2^(k−1−j)) < e^{λx}` ⇒ all leaves `< x` | **conditional** on `SiblingMGFFactorization` |

All `[propext, Classical.choice, Quot.sound]`.

Answer [analysis, using the Lean above]:

* The single sibling statement is `SiblingMGFFactorization`: at each tower level the two
  children `A_b = η^{(m)}_b`, `B_b = η^{(m)}_{bζ}` have exponential moment factorising,
  `E_b e^{λ(A_b+B_b)} ≤ (1+ε_m) (E_b e^{λ η^{(m)}_b})²`, at the saddle rate
  `λ_c ≈ √(2 log d / n)`, with weighted budget `Σ_m (n/2m) log(1+ε_m) = o(log d)`. With
  base `Z_2 = I_0(2λ)` (exact up to `O(1/p)`) it gives, through
  `max_lt_of_siblingFactorization`, the first-order REM maximum `√(2n log d)(1+o(1))`.
* It is **not weaker than the leaf statement**: by `telescoping` it is an exact
  reformulation of the leaf exponential-moment bound, i.e. of relation-count control at
  depth `≍ log d` (the deep rung). The tower reorganises the problem; it does not reduce it.
* It does **not** give the second-order term: any exponential-moment (Chernoff) bound
  misses the `−½ log L/√(2L)` correction; the second-order term needs the local tail
  `#{b : η_b > x} ≍ d·G(x)` in the window `x ≍ √(2n log d)` (a moderate-deviation local
  law for the empirical period distribution).
* The matching lower bound and the Gumbel law need pair decorrelation of exceedances over
  all pairs `(b, b')`; sibling pairs are `d` of the `≈ d²/2` pairs, so no statement about
  siblings alone supplies it.

*Sibling factorisation in the data* [probe, `mgf` mode; 8 cells, `n ∈ {64,256,1024}`,
`p` from `2^20` to `2^32`, 19 primes; per prime the normalised exponential moment
`Z_m(λ)` of every tower level `m = 2,…,n` over all `b ∈ F_p^×`, at
`λ ∈ {½λ_c, λ_c, −λ_c, 1.5λ_c}`; the telescoping identity holds to rounding in every row]:

* At `λ = ½λ_c` the leaf excess `log(Z_n/I_0(2λ)^{n/2})` is at most `0.11` in absolute value
  (mostly below `0.05`); at `λ = ±λ_c` it lies in `[−1.3, +2.0]`; at `1.5λ_c` it is strongly
  negative (down to `−7.7`), as it must be for `d` samples above the critical rate (the
  empirical moment is then carried by the maximum: the REM freezing regime).
* The weighted sibling ratios of the bottom levels are tiny and shrink with `p`
  (`m = 2`: `−5.7·10⁻⁶` at `p ≈ 2^20`, `−5·10⁻⁹` at `p ≈ 2^31`, the `O(1/p)` effect of the
  excluded frequency `b = 0`); the `O(1)` excess sits in the top one to three levels,
  which have the fewest cosets (`d, 2d, 4d`), and has either sign: it is the sampling
  fluctuation of an empirical exponential moment of `≈ d` terms at the critical rate, not
  a systematic dependence between siblings.
* So `SiblingMGFFactorization` holds in every probed instance at `λ ≤ λ_c` with a budget
  `e^{O(1)}`, far inside the `d^{o(1)}` the first-order bound needs. This is evidence for
  the model, not a step towards a proof: by `telescoping` the statement is the leaf
  statement.
