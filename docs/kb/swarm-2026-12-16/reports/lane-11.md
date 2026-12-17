STATUS: EXHAUSTED

# Lane 11 — low moments, multiplicative chaos, branching structure along the 2-power tower

Branch `claude/pp1216-l11-low-moments-chaos`. Target (C). Nothing here closes or narrows a
production statement. The lane produced: an exact cross-level recursion for the period tower
(new in this tree, kernel-checked), a kernel-checked lower bound at the square-root scale on
every short progression of dilates, a kernel-checked low-moment/kurtosis dichotomy, four
reproducible probes, and a no-go for the branching/low-moment programme with the obstruction
stated as reusable lemmas.

Notation: `μ_n ⊂ F_p^×`, `n = 2^k`, `d = (p-1)/n`, `η_b = Σ_{x∈μ_n} e_p(bx)`,
`M = max_{b≠0} |η_b|`, `β = log p / log n`.

## 1. Answer to the brief

1. **Exact recursion along the tower (derived, kernel-checked).** For `H = μ_m`, `ζ` a
   generator of `μ_{2m}`, children `A = η^{(m)}_b`, `B = η^{(m)}_{bζ}`, parent
   `P_b = η^{(2m)}_b = A + B`, quadratic twist `D_b = A − B`:
   `A·B = ½ Σ_{u∈μ_m} P_{b(1+ζu)}`, hence `D_b² = P_b² − 2 Σ_{u∈μ_m} P_{b(1+ζu)}`, and `A`, `B`
   are the two roots of `2X² − 2P_b X + Σ_{u∈μ_m} P_{b(1+ζu)}`. The level-`m` family is
   determined by the level-`2m` family up to one sign per parent (Gauss's construction by
   successive quadratics). Also `|A|² + |B|² = Σ_{u∈μ_m} P_{b(1−u)}` (conditional second
   moment of the Haar martingale on the coset tree). The tree already had the sum of the
   children, the parallelogram law and the same-level square recursion; the product
   identity is the missing cross-level statement.
2. **The tree is not a branching random walk; it is a random-energy model.** The
   Haar-martingale increment from level `2^j n` to `2^{j−1} n` carries the fraction `2^{−j}`
   of the leaf variance (exactly: twisted and untwisted second moments are equal,
   `_DyadicParallelogramInvariant.twisted_secondMoment_eq`). A tree field whose cumulative
   variance is convex in the depth is in the REM class (Derrida's GREM; Bovier–Kurkova;
   Fang–Zeitouni for increasing variance — external results, quoted from memory, not
   checked here): the maximum, including the second-order term, is that of independent
   leaves. Probe (`s16_l11_brw_rem`, 1,464 primes with `n ≥ 64`, `β` from 1.9 to 5): the
   statistic `u = 2d·P(S > M)` (`S` the sum of `n/2` independent `2cos`) has mean
   `1.021 ± 0.026`, mean log `−0.561` (Exp(1): `1`, `−0.577`), pooled KS `p = 0.45`. A
   log-correlated field would have `u` larger by a factor about `log d` (6 to 17 here). The
   sibling of the maximising leaf is `N(0,1)` (mean `0.03 ± 0.03`, sd `1.02`); for the 652
   tower primes the level-`j` ancestor of the maximum, minus the maximum, is `N(0,(2^j−1)n)`
   at every `j ≤ 8` (pooled means within `0.06`, standard error `0.04`; sd `0.98–1.04`), which
   is the REM position; extremes do not cluster (384 close pairs among the 64 largest
   leaves against 371 expected); and the conditional variance below a level-`j` node is
   `0.95–1.02` of the independent value in all 147 (cell, level) pairs.
3. **One-sided barrier estimate (proved) and why it does not iterate (proved).**
   `‖A‖ ≤ (‖P_b‖ + √(‖P_b‖² + 2‖Σ_{u∈μ_m} P_{b(1+ζu)}‖))/2`. For real periods the right side,
   with the sign kept, *equals* `max(|A|,|B|)`, and its only input beyond the parent sup is
   identically `2AB`. Feeding the target sizes `|P| ≤ √(2X)`, `|AB| ≤ X` returns
   `((√2+√6)/2)√X`, i.e. the constant inflates by more than `1.9` per level.
4. **Multiplicative-energy criterion (2608.15807 / Soundararajan–Xu) for `μ_n`.** The
   additive analogue of condition (2) is `N4 := E_+(μ_n) − (3n² − 3n) = o(n²)`. Exact probe
   values (fourth moment, rounded to the integer): `N4 = 24n × (number of orbits)`, orbit
   count Poisson with mean `≈ n³/(24p)`; total `N4` over all sampled primes is `0.80–1.00`
   of the prediction `(n⁴ − 3n² + 3n)/p`; `N4 = 0` exactly for all 759 sampled primes with
   `β ≥ 3.2`. So the criterion holds (heuristically and in every probe instance) iff
   `p ≫ n²`, and holds with zero excess for most primes once `p ≫ n³`. What is *proved* at
   production is only `E_+ ≤ 53 n^{5/2}` (`HeathBrownKonyaginStepanov`), so condition (2)
   is open at production; it is the depth-two rung (`PeriodKurtosisBound`). Condition (3)
   (no single prime carries a positive share) has the tower analogue "no level carries a
   positive share of the variance", which is false: the last level carries exactly half.
   The martingale CLT behind the criterion therefore has no analogue along the tower.
5. **Can low moments control the max?** No, in three independent ways: (a) Markov over `d`
   dilates worsens as the moment order drops (in tree,
   `_DoorIVFractionalMomentNoMaxGain`); (b) the tower gives no conditioning gain (item 2);
   (c) the one inequality in which a first moment bounds a sup — on the dual side,
   `sup_b |#(bμ_n ∩ [1,t]) − nt/(p−1)| ≤ E_{χ ⊥ μ_n} |Σ_{m≤t} χ(m)|` — is where Harper's
   method lives, and it loses the full factor `√d`: probe `s16_l11_dual_l1` measures
   `E|S_χ| ≈ 0.67–0.83 √t` against a true sup of `2.5–8 × √(nt/p)` (rows with `nt/p ≥ 1`;
   the first-moment bound is 10 to 210 times the truth there); the first moment is
   pinned from below at `√t` up to constants by Hölder (kurtosis), so the Harper gain
   `(log log)^{−1/4}` is the most this route can ever give. The low-moment question itself
   is the depth-two rung: bounded kurtosis ⇒ `E|η| ≥ √(n/κ)` (proved, §2).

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
| `s16_l11_dual_l1.py` | prefix-deviation sup against the first moment of character sums over the `d` characters trivial on `μ_n`; exact counts, FFT checked by Parseval | §1 item 5(c) |

Periods are double-precision sums of `n/2` cosines; the exact identities `Σ_i η_i = −1` and
`Σ_i η_i² = p − n` are asserted per prime. The reference tail is a saddlepoint formula
validated in the script against Fourier inversion (4 digits at `n = 64`, 5 at `n = 256`).

Low moments: `E|η|^{2q}/n^q` agrees with the independent-cosine model to 4–5 digits
(`q = 1/2`, `n = 256`, `p ≈ 2^32`: `0.79828` measured, `0.79827` model, `0.79788` Gaussian).
There is no better-than-square-root cancellation in the period family.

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
| 2611.05492 (unverified external; abstract and introduction read) | low moments via comparison with a critical multiplicative chaos; random-walk barrier argument at `q = 1/2` | Haar martingale on the coset tree | variance profile along the tower; BRW-vs-REM test of the maximum, its second-order term, path and clustering | the chaos needs constant variance per scale (Mertens); the tower has geometric variance per level; REM confirmed; `s16_l11_brw_rem.py` |
| 2609.15937 (unverified external; abstract and introduction read) | derandomisation: low moments of a deterministic family from second-moment orthogonality on short sums | the `d` characters trivial on `μ_n`, character sums `S_χ(t)`, prefix deviations of `bμ_n` | exact duality prefix deviation = Fourier transform of `χ ↦ S_χ(t)`; sup ≤ first moment; measured both | first moment shows the Harper drop (`L1/L2` from `0.795` to `0.75`, symmetric under `t ↔ p/t`), but the sup bound loses `√d`; `s16_l11_dual_l1.py` |
| 2508.18394 (proof of its Theorem 8 read and checked: it is the large sieve applied to the short-interval sum) | large sieve as a lower bound for short-interval mean squares | period family on a progression of dilates; `FejerPeriodAlignment`; `_G80QSmallDifferencePairForm` | finite-field version with the Fejér kernel; formalised | `_S16L11DilateProgressionOmega.lean`: square-root scale attained in every progression of `2n` dilates, unconditional |
| 2611.18825 (unverified external; abstract, hypotheses and theorem statements read) | ratios conjectures ⇒ binary additive problems with power saving; Sawin's function-field estimates | — | looked for a ratio-type average whose truth would imply a period bound | none: moments of periods are moments of Jacobi sums (complete sums), not ratios of `L`-functions; the incomplete-sum face (prefix counts) would need a ratios statement for the thin family of order-`d` characters, which is stronger than and not implied by anything available; no artifact |

## 5. Refuted routes, with the obstruction

1. **Branching-random-walk / log-correlated structure on the coset tree.** Obstruction:
   geometric variance profile (exact) ⇒ REM class. Evidence: `u ~ Exp(1)` over 1,464 primes;
   no path, sibling or clustering signature. Consistent with the earlier in-tree verdicts
   (`_AvMC1_ChaosLogDecorrelation`, `MATCHING-MATH` note), now with the reference law exact,
   `n` up to 4096 and a `p`-sweep.
2. **Tower barrier recursion.** Obstruction: `barrier_tight` (the estimate is an identity),
   `sum_parent_shifted_coset` (its input is the sibling product), `barrier_inflation`
   (constant ×1.93 per level). The tower transports the wall without loss and without gain.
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
- The probes reach `log₂ d ≤ 24` and `β ≤ 5`; production has `log₂ d` between about 100 and
  225. No drift in `p` was seen at fixed `n`, but this is evidence about the model, not a
  bound.
- Structured primes: at `p = 65537`, `n = 64` (`2 ∈ μ_n`) the maximum is `5.45√n` against a
  typical `3.4√n` (`u ≈ 0`), with 5 relation orbits against `0.17` expected: `μ_n` contains
  `±2^{j/2}` and about `2 log₂ p` terms add coherently. The effect is `O(log p)` in absolute
  size and matters only for `n ≲ (log p)²`.
- One cell of the full run (`n = 64`, tower, `p ≈ 2^30`) had KS `p = 0.003` among 35 cells.
  The `recheck` mode re-samples it on the next 120 primes of the same progression: mean
  `u = 0.948`, KS `p = 0.93`. The first sample contains the short-relation prime quoted in
  §3; the deviation is a multiple-testing fluctuation.

## 7. Open leads, ranked by honest estimate of value for (C)

1. **Depth-two rung at production** (`E_+(μ_n) = 3n²(1+o(1))` for a named prime with
   `p ≥ n⁴`): the first open rung, the exact content of the energy criterion, and by
   `l1_floor_of_kurtosis` equivalent in strength to "the first moment is at the square-root
   scale". True with zero excess in every probe instance with `β ≥ 3.2`; known only at
   `n^{5/2}`. A proof for 2-power `n` would be new mathematics; no route found here.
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
