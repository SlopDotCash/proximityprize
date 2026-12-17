STATUS: EXHAUSTED (follow-up items 1-4 done: certified ceilings, kernel-checked pole-line ceilings at F_{(3·2^30+1)^6}, index-≤4 wall compiled, field-class table)

# Lane 21: extension fields with the smooth domain in the base field (swarm 2026-12-16)

Branch `claude/pp1216-l21-extension-field-base-domain`. Every claim names its field and carries a
label: **[L]** Lean, axiom-clean; **[P]** reproducible probe; **[A]** analysis only; **[X]** an
external paper's theorem. For [X], I either read the proof (stated) or did not.

## Headline

1. **Decision (tasks 0–1): the base-field object governs. Fact 1 is a normalisation artifact.**
   For `F = 𝔽_{p^e}` with `μ_n ⊂ 𝔽_p`, every coding quantity of `RS[F, μ_n, k]` is a base-field
   object. Lists are base lists of the `e`-interleaved code (ABF26 Lemma 2.21, in-tree
   `lambda_extensionCode_eq_lambda_interleaved`). Bad scalars of a line are bad points of a
   structured `e`-dimensional `𝔽_p`-affine family. The repository writes its character-sum
   objects (`eta`, `DCEnergyBound`, `WallHolds`, `lineIncidence`) over the code's field `F`. Over
   `F` they contain `p^{e−1} − 1` nonzero frequencies, `ker Tr`, where `η_b = n`. These
   frequencies are the base field's `b = 0` term spread over a trace fibre: the DC term of a
   base-field domain is `n^{2r}/p`, not `n^{2r}/|F|`. So task 2 is live and task 3 is not, in
   the sense the brief meant. Fact 1 has a coding shadow, but it is a cap rather than an attack
   (item 3).
2. **[L] Base field 𝔽_p, p = 3·2^30 + 1, n = 2^30 (index 3).** The repository's wall
   `WallHolds μ_{2^30}` holds there: `‖η_b‖² ≤ 3n` implies `DCEnergyBound G r` for all `r`
   (`dcEnergyBound_of_normSq_le_three`). The classical bound gives `‖η_b‖² ≤ 3n` for index
   `≤ 4`, and the composition is now compiled: **[L]** `dcEnergyBound_constIndex_le_four`
   (`WallHolds G_χ` for every subgroup of index 2, 3 or 4 of any field with `q ≥ 16`; §8.3).
   [P] The exact cubic Gauss periods give
   `max|η_b| = 37262.69 = 0.767·√(2n ln 3)`.
   **Over 𝔽_{p^e}, e ≥ 2:** the same wall is false (`not_dcEnergyBound_of_subfield`); at
   Goldilocks `e = 3` it already fails at `r = 3`.
3. **[L] Extension `F ⊋ K`, base-valued lines:** a scalar `γ ∉ K` at which a base-valued line is
   close forces joint agreement (`jointly_agree_of_not_mem_range`). Every base-valued line
   therefore has at most `|K|` MCA-bad scalars (`card_bad_scalars_le`). The subgroup-sumset /
   KKH26 / Kambiré lines `(X^{rm}, X^{(r−1)m})` are base-valued, so in this setting they are
   capped at `p`.
4. **[X, proof read] + [P] Extension 𝔽_{p^e}, μ_n ⊂ 𝔽_p:** the real attack is the
   Crites–Stewart pole line (CS25 Thm 3 = ABF26 Thm 4.18). It is a base-field list effect, not a
   character effect. Evaluated at `p = 3·2^30 + 1`, `e = 5` (certified, §8.1), it puts the MCA
   first failure at **≤ 502,974,251** errors at rate 1/2, and at ≤ 776,368,174 / 919,327,035 /
   993,615,004 at rates 1/4, 1/8, 1/16 (n = 2^30); each further `e` adds one error. That is
   17.1M errors (1.6% of n) **below** the field-generic Lean ceiling 520,093,680
   (`McaPoleProduction.production_all`). These are evaluations of a published theorem, not a new
   bound. **[L] kernel-checked at 𝔽_{(3·2^30+1)^6}:** `2^-128 < ε_MCA` at 503,054,336 /
   776,470,528 / 919,601,152 / 993,787,904 errors (`epsMCA_pole_ceiling_p0_sextic*`, §8.2), the
   pole-line count proved from scratch with one `4096`-block checked by `decide`. At Goldilocks
   `e = 3, 4` the CS25 bound is weaker than the field-generic ceiling at rates 1/2, 1/8, 1/16
   and stronger at rate 1/4 (791,360,786 < 792,723,457).
5. **Decoupling.** At `𝔽_{(3·2^30+1)^e}` the base-field analytic wall is true (item 2), yet `δ*`
   sits strictly below every prime-field upper bracket (item 4). For extension fields with a
   base-field domain, the Gauss-period wall does not pin `δ*`. The base list size does.

6. **[P] The answer is field-dependent (§8.4).** By published ceilings, the first-failure
   threshold depends on the field class and the budget `⌊|F|/2^128⌋`. For `|F| ≳ 2^186`, the
   lowest published MCA ceilings at all four rates belong to extension fields whose domain
   lies in the subfield `𝔽_{3·2^30+1}`. At `|F| ≈ 2^158`, the repository's designated prime
   (budget `2^30`) has much lower ceilings (313,174,699 at rate 1/2). The prime-field bracket
   table in `full-prize-review.md` is one row of this field-dependent answer.

None of this is a result about the repository's prime fields `𝔽_p`, `p ≈ 2^158…2^256`.
Production (C) and the prime-field (A)/(B) brackets are untouched.

## 0. What the targets allow (task 0)

Source: ABF26 rev. 3 (ePrint 2026/680, July 6 2026), read locally from the PDF text.

- §1 states the MCA challenge for `C := RS[F, L, k]` with `L` smooth, field unrestricted, only
  "assuming |F| is sufficiently large". The LD challenge is stated "as in the grand MCA
  challenge". Def 2.12 makes smooth `L ⊆ F` a coset of a 2-power-order subgroup of `F^*`.
- Scope sentence: ideally for every RS code, "mostly" for smooth `L`, `k ≤ 2^40`,
  `|F| < 2^256`. A resolution is per code `C`, so the field is part of the input. It is not the
  prover's choice: the challenge is to determine `δ*_C` for the given code. The repo's
  `full-prize-review.md` reads it the same way ("The sponsor gives the field and smooth
  evaluation domain as inputs").
- Extension fields are explicitly in scope. ABF26 §2.6 defines extension codes. §6.4 works the
  KoalaBear sextic with `L ⊆ B` (base field) and gives the ceilings in Tables 4 and 6.
- Why the repo fixed prime fields: ABF26 itself names "prime fields over smooth domains" as "our
  main point of interest" (§4, after Thm 4.19). The repo's two designated length-`2^30` primes
  are, per `full-prize-review.md`, "repository benchmarks". A field must have `2^30 | |F^×|`. For
  a **base** field this forces `p ≡ 1 mod 2^30`. The smallest such prime is `3·2^30 + 1`
  (Goldilocks has 2-adicity 32). The 31-bit production fields cannot hold `μ_{2^30}`: BabyBear's
  2-adicity is 27, KoalaBear's 24, Mersenne31's 1.
- Lane 20 report: none on its branch at the time of writing (only probes), so there was nothing
  to deduplicate.

## 1. Which characters the route needs (task 1), in the repo's own definitions

- `SubgroupGaussSumSecondMoment.eta ψ G b = ∑_{y∈G} ψ(b·y)` with `ψ : AddChar F ℂ` primitive on
  the **code's field** `F`. `DCEnergyCorrection.DCEnergyBound G r` is
  `|F|·E_r(G) − |G|^{2r} ≤ |F|·(2r−1)‼·|G|^r`, again `q = Fintype.card F`.
  `_WallCapstone.WallHolds := ∀ r, DCEnergyBound G r`. `CharSumDeltaStarBridge` and
  `IncidencePeriodBridge.lineIncidence G s₀ s₁ = #{γ ∈ F : s₀ + γ s₁ ∈ G}` count over `F`.
- `rEnergy G r` (additive energy) is intrinsic to `G`: it does not depend on `F`. For `G ⊆ K`:
  - the big-field DC-subtracted moment is
    `∑_{b∈F^×} |η^F_b|^{2r} = p^{e−1}·(p E_r − n^{2r}) + (p^{e−1} − 1)·n^{2r}` [A]. It follows from
    lane 10's `sum_trace_eq_sum_base`: `η^F_b = η^K_{Tr b}`.
  - The second summand is the `ker Tr` block, a `p^{e−1} − 1`-fold copy of the base DC term.
- **[L]** `card_pow_le_card_mul_rEnergy`, `card_pow_le_subfield_card_mul_rEnergy`:
  `|G|^{2r} ≤ |K|·E_r(G)`.
- **[L]** `not_dcEnergyBound_of_subfield`: `DCEnergyBound` over `F` fails once
  `|K|(|F|·W_r + n^{2r}) < |F|·n^{2r}`. `goldilocks_cubic_wall_hypothesis` checks this inequality
  at `p = 2^64 − 2^32 + 1`, `|F| = p^3`, `n = 2^30`, `r = 3`.
- **The coding quantities never need big-field characters.** (B): `|Λ(C_F^{≡m}, δ)| =
  |Λ(C_B^{≡em}, δ)|` (ABF26 L2.21; in-tree `CodingTheory.lambda_extensionCode_eq_lambda_interleaved`).
  (A): a line `{u₀ + γu₁ : γ ∈ F}` is an `e`-dimensional `𝔽_p`-affine family of `e`-interleaved
  base words, with the multiplication-matrix structure `γ ↦ M_γ`. Any character-sum count
  inside those objects is a sum over `𝔽_p`. When the repo formula
  `count = (1/q)∑_b ψ(…)` is applied over `F` to base-field data, it collapses fibre-wise to the
  base-field formula. The `ker Tr` frequencies become exactly the base `b = 0` term.
- **Verdict.** The route needs the **base-field** object, and the in-tree definitions
  instantiated at `F := 𝔽_p` are the right ones. The literal big-field object is false (fact 1)
  but irrelevant. The repo's own capstone (`_WallCapstone`) records that its `M → δ*` glue
  (`RealizedIncidenceBudget`) is vacuous at prize budgets for prime fields. Nothing in-tree
  converts the base-field wall into a `δ*` statement for extension codes either (§4, item 5).

**The two facts, checked.**
- Fact 1 is correct and already known. In-repo it is lane 10 (`exists_subfield_period_eq_card`,
  `kerTr_sum_eta_re_ge`, `salem_constant_ge_of_subfield`); classically it is the trace identity.
  Its coding consequence (CS25 Thm 3, Conjectures 5/6: replace `δ` by `H_p(δ)` in
  characteristic `p`) is published.
- Fact 2 is correct for lists and already known: ABF26 L2.21, BCFW25 D.3, in-tree.
- Fact 2 is imprecise for lines: a line over `F` is not an interleaved line over `𝔽_p`. It is an
  `e`-dimensional affine family with the `M_γ` structure.
- Fact 2's "thick" claim is **wrong for the 64-bit prime**. `n = 2^30 = p^{0.47} < √p = 2^32`, so
  `|η| ≤ √p` is vacuous at Goldilocks. It equals the trivial bound even at `n = 2^32` [P]. It is
  right for BabyBear (`n = 2^27`, index 15, bound `2^{15.35}`) and for `3·2^30 + 1` (index 3).

## 2. Task 2: what the classical bound gives (base field 𝔽_p only)

- **[L]** `rpow_sum_nonzero_le_of_normSq_le`: if `‖η_b‖² ≤ c·n` for every `b ≠ 0`, then
  `qE_{s+1} − n^{2(s+1)} ≤ (cn)^s (qn − n²)`.
- **[L]** `dcEnergyBound_of_normSq_le_three`: `‖η_b‖² ≤ 3n` for every `b ≠ 0` implies
  `DCEnergyBound G r` for every `r`, i.e. `WallHolds G`. It uses `3^s ≤ (2s+1)‼`, also proved.
- **[L]** `constIndex_bound_sq_le_three`: `(((m−1)√q+1)/m)² ≤ 3(q−1)/m` for `m ∈ {2,3,4}`,
  `q ≥ 16`.
- Composition with the in-tree constant-index bound: in-tree `eta_constIndex_norm_le` (index
  `m`, `‖η_b‖ ≤ ((m−1)√q+1)/m`) plus in-tree `orderOf_mul_card_Gchi` (`m·|G_χ| = q − 1`) gives
  `WallHolds` for every subgroup of index ≤ 4. **[L] compiled in the follow-up:**
  `dcEnergyBound_constIndex_le_four` (§8.3).
- **Numbers** ([P] `s16_l21_extension_brackets.py`, `s16_l21_cubic_periods.py`):

| base field, domain | index m | classical `max‖η‖` | vs `√(2n ln m)` | wall for all `r` |
|---|---|---|---|---|
| `3·2^30+1`, `μ_{2^30}` | 3 | `2^{15.21}`; exact cubic periods give 37262.69 | 0.779 (classical), 0.767 (exact) | yes (`‖η‖² ≤ 0.431·3n`) |
| BabyBear, `μ_{2^27}` | 15 | `2^{15.35}` | 1.55 | no (only `r ≥ 15`) |
| KoalaBear, `μ_{2^24}` | 127 | `2^{15.48}` | 3.59 | no |
| Goldilocks, `μ_{2^30}` | `2^{34}−4` | `2^{32} > n` | vacuous | no |

  - **Walls discharged.** For base fields of index ≤ 4, the repo's analytic wall `WallHolds`
    and the per-frequency target (C) hold, with constant 0.78 against `√(2n ln m)`. For
    BabyBear, (C) holds with constant 1.55 but `WallHolds` does not follow.
  - **What is not discharged.** No coding wall. The wall-to-`δ*` glue is the missing link even
    for prime fields (`_WallCapstone`). For extension fields, the base list size governs
    instead (§3).

## 3. Task 3: the coding shadow of fact 1, and the real attack

- **[L]** `jointly_agree_of_not_mem_range`: proved for an arbitrary field extension `K → F`.
  The functionals `μ, φ : F →ₗ[K] K` with `(μ,φ)(1) = (1,0)` and `(μ,φ)(γ) = (0,1)` are pushed
  through the coefficients.
- **[L]** `card_bad_scalars_le`: at most `|K|` MCA-bad scalars for any base-valued line.
  - For base-valued data, "jointly matched by `K`-polynomials" equals "jointly matched by
    `F`-codewords": apply `μ` coefficientwise.
  - So the extension code is **immune** to every base-valued construction beyond `p` scalars.
    This covers the subgroup-sumset, KKH26 and Kambiré monomial lines.
  - At Goldilocks `e = 3`, `p < 2^{-128}|F| = 2^{64}`: those families cannot fail the budget.
- **The bad instance that does exist** (CS25 Theorem 3; I read the proof):
  - Take `u ∈ 𝔽_p^n` with a large list in `RS[𝔽_p, μ_n, k+1]`, `a ∈ F ∖ 𝔽_p`, and the line
    `u₀ = u/(x−a)`, `u₁ = −1/(x−a)`.
  - Then `λ` is bad iff `λ = P(a)` for some `P` in that base list, and `u₁` is far.
  - [P] Part 1 checks the identity by brute force over every `λ ∈ 𝔽_{p^e}`: `p ∈ {17,…,113}`,
    `e = 2, 3`, `n = 8`. All seven cases match, and `u₁` is far in each.
  - [P] Part 2 compares, at equal `|F|`, the same construction in a prime field: `n = 16`,
    `k = 4`, `f = 10`.
    - `F_{17^2}`: ε = 0.727 versus 0.148 in `F_257`.
    - `F_{17^3}`: 0.064 versus 0.0012.
    - `n = 32`, `k = 4`, `f = 26`: `F_{97^2}` 0.561 versus 0.013; `F_{193^2}` 0.109 versus
      0.00086.
  - These are small cases, chosen to show the mechanism only. The production statement is the
    exact CS25 formula below.
  - It is a **list** phenomenon: the base alphabet `p` makes base lists large and the pole at `a`
    exports them to `F`. Characters play no role.

## 4. Brackets for extension fields with a base-field domain (task 4)

The table lists first-failure error counts at `n = 2^30`, tolerance `2^{-128}`, over
`F = 𝔽_{p^e}` with `μ_{2^30} ⊂ 𝔽_p`. These brackets are separate from the prime-field ones. [P] is
`_out_s16_l21_extension_brackets.txt`; it reproduces ABF26 Table 6 at KoalaBear⁶, `n = 2^21`:
0.467831 against the paper's 0.468.

| rate | Johnson (floor, any field) | (A) ceiling, field-generic Lean (main) | (A) ceiling CS25, `p=3·2^30+1`, `e=5` (+1 per `e`) | (B) ceiling, base Elias, same field | Goldilocks³ (A) CS25 |
|---|---|---|---|---|---|
| 1/2 | `n(1−√ρ)` = 314.5M | 520,093,680 (`production_all`) | **502,974,251** | 502,973,390 | 520,105,504 (weaker) |
| 1/4 | 536.9M | 792,723,457 (`SponsorPaddedDeepMca.production`) | **776,368,174** | 776,367,361 | 791,360,786 (stronger) |
| 1/8 | 694.1M | 926,941,185 (same) | **919,327,035** | 919,326,371 | 929,995,159 (weaker) |
| 1/16 | 805.3M | 1,000,341,505 (same) | **993,615,004** | 993,614,487 | 1,000,613,005 (weaker) |

(Follow-up correction: the first version labelled these "`e = 5..7`" with one value. The
certified values rise by one error per `e`; see §8.1. It also called the lower-rate main-line
ceilings "prime-field table only". They are field-generic Lean: `SponsorPaddedDeepMca.production`
takes any finite field with `|F| < 2^256` and a smooth domain.)

- **Ceilings.** For extension fields with a small base prime, the binding ceiling is the
  base-field Elias / CS25 radius, ≈ `1 − ρ − h(δ)/log₂ p`. It is already in the literature
  (CS25 Thm 3 [X, proof read]; ABF26 Tables 4/6 for KoalaBear). The new content here is its
  evaluation at the only `n = 2^30` base prime and its comparison with the main-line ceilings.
  - At 31-bit bases (BabyBear `n = 2^27`, KoalaBear `n = 2^24`) the analogous ceilings sit at
    0.4677–0.4678 (rate 1/2).
  - At Goldilocks, CS25 lies above the field-generic Lean ceilings at rates 1/2, 1/8 and 1/16,
    and below at rate 1/4 (791,360,786 < 792,723,457).
- **Floors.**
  - (B): the main-line `MultipleOmissionJohnson` list bounds (`40n, 32n, 14n, 14n` at
    `n − t` errors, every injective domain and width) are field-generic as stated in
    `full-prize-review.md`; I did not re-check the Lean statement. They give first failure
    `≥ n − t + 1` whenever the budget `⌊p^e/2^128⌋` covers them: Goldilocks³ (`2^64`) and
    `(3·2^30+1)^{6,7}` qualify, `(3·2^30+1)^5` (`2^{29.9}`) does not.
  - (A): only the Johnson-range BCHKS25 Thm 4.12 [X, not re-read]. The main-line prime-field
    floors (344,548,886 etc.) are stated for primes `P_BLS ≤ p < 2^256` and do not transfer
    without re-checking their characteristic hypotheses.
  - Note: at `|F| ≈ 2^{155..158}` with `n ≈ 2^{27..30}`, even the `O(n)/|F|` unique-decoding error
    is about `2^{-128}`. BabyBear⁵ and `(3·2^30+1)^5` are marginal fields for 128-bit MCA at any
    radius.
- **Do known results pin the answer?** For lists, no: the gap Johnson → base Elias is open, as
  for prime fields. It is a base-field, `em`-interleaved list problem over alphabet `p`.
  - CS25 Conjectures 5/6 conjecture the CS25 ceiling is tight. If they hold, the extension-field
    `δ*` is the base-alphabet Elias radius up to `o(1)`.
  - For base primes near `n` (index 3), `RS[𝔽_p, μ_n]` is a near-full-length RS code.
    BKR06/GHSZ02-type super-polynomial lists are the relevant obstruction, and they are themselves
    base-field objects.

## 5. Per-item table

| idea | in-repo object | what I did | outcome |
|---|---|---|---|
| fact 1 in energy form | `DCEnergyBound`, `rEnergy` over `F` | Cauchy–Schwarz over the subfield sumset | [L] wall over `𝔽_{p^e}` false; true DC is `n^{2r}/p` |
| fact 1 in coding form | `mcaEvent` on base-valued lines | dual-functional confinement | [L] ≤ `|K|` bad scalars; sumset/KKH lines capped |
| fact 2 | `lambda_extensionCode_eq_lambda_interleaved` | checked against ABF26 L2.21 and CS25 | known; imprecise for lines (`e`-dimensional families) |
| classical bound to wall | `eta_constIndex_norm_le`, `WallHolds` | sup-to-energy plus the double-factorial inequality | [L] `WallHolds` from `‖η‖² ≤ 3n`; index ≤ 4 arithmetic [L]; composition [A] |
| exact base periods at `3·2^30+1` | `eta` at index 3 | Gauss's period cubic, brute-checked at 6 small primes | [P] max = 0.767·√(2n ln 3) |
| big-field attack (task 3) | CS25 pole line | brute force plus identity sweep | [P] identity exact; extension ε ≫ prime ε at equal `|F|` |
| production ceilings | ABF26 Thm 4.18, L3.7 | exact lgamma evaluation | [P] table above |

## 6. Refuted or closed routes

- "Prove (C) over `𝔽_{p^e}` for a base-field domain": false (fact 1; [L] energy form). Moot,
  because the coding objects are base-field ones.
- "The base-field Gauss-sum bound improves extension-field `δ*`": it does not. The wall can hold
  while `δ*` sits below every prime-field ceiling (`3·2^30+1`). The extension threshold is set by
  base list sizes.
- "Sumset / KKH lines are the worst case for extension codes": they are not. They are capped at
  `|K|` ([L]), while the pole line exports `≈ |F|` (CS25).

## 7. Open leads (honest estimates)

1. (~15%, modest value) **Sharpen the Lean ceiling to the certified value.** The kernel-checked
   rate-1/2 value 503,054,336 sits 80,946 errors above the certified 502,973,390 of the same
   argument. Closing the gap needs `C(n,t)` at `n = 2^30` without block superadditivity, e.g. a
   Robbins-bound lemma `C(n,t) ≥ …` with `Real.log` bounds that `norm_num` can check. A
   `32768`-block gives 502,988,800 if the kernel handles `32768!` (not tried).
2. (~10%) **Extension-field MCA floor above Johnson.** Port a main-line safety proof to
   characteristic ≈ `2^{31.6}`. The prime-field Lean floors are stated for `ZMod p`, `p ≥ P_BLS`.
   For extension fields the only floors are the published field-generic ones in §8.4.
3. (~5%) **Do the designated-prime constructions transfer to `𝔽_{p0^5}`?** That field has
   budget `2^{29.9}`, like the first designated prime. Its base-valued lines are capped at
   `p0 = 2^{31.6} > B` bad scalars (§3), so the cap does not exclude them. If the septic-core
   or KKH26 constructions transfer, `𝔽_{p0^5}` would sit near 313M rather than 503M at rate 1/2.
4. (<1%) Nothing here transfers to the prime-field (C) wall. `𝔽_p` has no subfields, and
   lane 10 shows any proof of (C) must use primality.

## 8. Follow-up (integrator round 2)

### 8.1 Exact ceilings [P], `s16_l21_certified_ceilings.py`

- **Method.** `ln C(n,t)` is enclosed with Robbins' two-sided Stirling bound
  `1/(12m+1) < ln m! − (m+½)ln m + m − ½ln 2π < 1/(12m)`, in `mpmath.iv` interval arithmetic at
  300 bits. Every other quantity is an exact integer.
- For each criterion the script certifies the sign at `t` and at `t − 1`, and prints both
  margins. The smallest margin in the table is 0.55 nats, against an enclosure width below
  `10^{-8}`.
- **Result.** Every first-round float integer is confirmed for `e = 5`. The certified value rises
  by one error for each further `e`.

| field, `n = 2^30` | rate | (A1) MCA, CS25 Thm 3 = ABF26 Thm 4.18 | (B) list, ABF26 L3.7 (Elias) + L2.21 | (A2) MCA, pole line + averaging (the Lean argument) |
|---|---|---:|---:|---:|
| `𝔽_{p0^5}`, `p0 = 3·2^30+1` | 1/2 | 502,974,251 | 502,973,390 | 502,973,389 |
| | 1/4 | 776,368,174 | 776,367,361 | 776,367,360 |
| | 1/8 | 919,327,035 | 919,326,371 | 919,326,369 |
| | 1/16 | 993,615,004 | 993,614,487 | 993,614,486 |
| `𝔽_{p0^6}` | 1/2 | 502,974,252 | 502,973,391 | 502,973,390 |
| | 1/4 | 776,368,175 | 776,367,362 | 776,367,361 |
| | 1/8 | 919,327,036 | 919,326,372 | 919,326,371 |
| | 1/16 | 993,615,005 | 993,614,488 | 993,614,487 |
| `𝔽_{p0^7}` | four rates | 502,974,253 / 776,368,176 / 919,327,037 / 993,615,007 | 502,973,392 / 776,367,363 / 919,326,373 / 993,614,489 | 502,973,391 / 776,367,362 / 919,326,372 / 993,614,488 |
| Goldilocks³ | four rates | 520,105,504 / 791,360,786 / 929,995,159 / 1,000,613,005 | 520,105,502 / 791,360,784 / 929,995,157 / 1,000,613,003 | 520,105,501 / 791,360,783 / 929,995,156 / 1,000,613,002 |
| Goldilocks⁴ | four rates | 520,105,505 / 791,360,787 / 929,995,160 / 1,000,613,006 | 520,105,503 / 791,360,785 / 929,995,158 / 1,000,613,004 | not applicable (label separation fails) |

- **Sanity row.** KoalaBear⁶ at `n = 2^21`, rate 1/2, gives `981,112 / 2^21 = 0.46784`, against
  ABF26 Table 6's 0.468.
- **What each column is.**
  - (A1) evaluates **CS25 Theorem 3 = ABF26 Theorem 4.18** (stated there for `ε_ca`; the pole
    line's `u₁` is far, so the same scalars are MCA-bad).
  - (B) evaluates the **Elias-type single-term volume bound** (ABF26 Lemma 3.7 / Cor 3.8) on the
    base `e`-interleaved code via **ABF26 Lemma 2.21** (BCFW25 D.3; in-tree
    `lambda_extensionCode_eq_lambda_interleaved`). It is a list ceiling.
  - (A2) is the deterministic form proved in Lean (§8.2): some base word has
    `≥ C(n,t)(p−1)^t/p^{n−k−1}` base polynomials of degree `≤ k` at distance `t`. It is valid when
    that count exceeds `B = ⌊|F|/2^128⌋` and `n + (B+1)²k < |F|`. The second condition fails at
    Goldilocks⁴, BabyBear⁸ and KoalaBear⁸.
- **All three are evaluations of published or elementary theorems at parameters the repository
  had not tabulated. None is a new bound.** They are ceilings: they show MCA failure at that
  error count.
- No integer in the first-round report differed for the field it was computed at (`e = 5`). The
  correction is the `e`-dependence: "e = 5..7" with one value was imprecise, and the table and
  headline now say `e = 5` (+1 per `e`).

### 8.2 Lean: the pole-line count and kernel-checked ceilings at `𝔽_{(3·2^30+1)^6}` [L]

`ArkLib/Research/ProximityGap/Frontier/_S16L21PoleLineCeiling.lean`, namespace
`ArkLib.ProximityGap.Frontier.S16L21Pole`. All theorems are axiom-clean.

- **What main had.** Main has no ABF26 Thm 4.18 / CS25 Thm 3. `McaPoleFailure.production_all`
  and `SponsorPaddedDeepMca.production` are field-generic ceilings (520,093,680 etc.), but their
  construction does not use a subfield, so instantiating them cannot give the lower values.
  Reused: `FarCosetExplosion.epsMCA_ge_far_incidence` (the far-direction MCA lower bound) and
  `CodingTheory.card_filter_hammingDist_eq` (the Hamming shell count).
- **Field-generic theorems.** These hold for any `[Field K] [Field F] [Algebra K F]` and any
  domain `D = algebraMap ∘ d`.
  - `pole_line_bad_scalar`: if `P` (natDegree `≤ k`) agrees with `U` on `S`, then at `γ = P(a)`
    the line `U/(x−a) + γ·(−1/(x−a))` agrees on `S` with `(P − P(a)) /ₘ (X − a) ∈ RS[F, D, k]`.
  - `pole_line_far`: `−1/(x−a)` agrees with a codeword on at most `k` points.
  - `exists_word_many_close`: the averaging count over base words.
  - `epsMCA_ge_pole_line`: if `(m−1)|K|^n < |K|^{k+1} C(n,t)(|K|−1)^t` and `n + m²k < |F|`, then
    `m/|F| ≤ ε_MCA(RS[F, D, k], δ)` for any `δ` with `(1−δ)n ≤ n − t` and `k < (1−δ)n`. A pole
    `a` is chosen off the domain and off all `m²` difference-root sets, so the `m` labels `P(a)`
    are distinct.
  - `choose_pow_le`: `C(b,c)^N ≤ C(Nb, Nc)` (from Vandermonde). `count_of_blocks` reduces the
    `2^30`-length count to one block inequality `2·q^h ≤ C(4096,c)(q−1)^c`.
- **Kernel-checked numerics.**
  - `block_rate_half` … `block_rate_sixteenth`: four `4096`-blocks, proved by `decide` on the
    factorial formula. These are ~65k–120k-bit naturals, run on the kernel's GMP arithmetic.
  - No `native_decide`. The whole file checks in about 10 s.
  - Sanity check: the same `decide` refutes the false variant with the factor 16 in place of 2.
- **Ceilings.** For any `K`-algebra `F` with `|K| = 3·2^30 + 1`, `|F| = |K|^6`, and any length-`2^30`
  domain inside the image of `K` (in particular the smooth `μ_{2^30} ⊂ 𝔽_{p0}^×`), the statement
  is `2^-128 < ε_MCA(RS[F, D, k], t/2^30)`:

| rate | theorem | `k` | `t` (kernel-checked) | certified sharp (A2) | loss |
|---|---|---|---:|---:|---:|
| 1/2 | `epsMCA_pole_ceiling_p0_sextic` | `2^29` | 503,054,336 | 502,973,390 | 80,946 |
| 1/4 | `epsMCA_pole_ceiling_p0_sextic_quarter` | `2^28` | 776,470,528 | 776,367,361 | 103,167 |
| 1/8 | `epsMCA_pole_ceiling_p0_sextic_eighth` | `2^27` | 919,601,152 | 919,326,371 | 274,781 |
| 1/16 | `epsMCA_pole_ceiling_p0_sextic_sixteenth` | `2^26` | 993,787,904 | 993,614,487 | 173,417 |

  - All four lie below the field-generic Lean ceilings 520,093,680 / 792,723,457 / 926,941,185 /
    1,000,341,505, by 17.04M / 16.25M / 7.34M / 6.55M errors.
- **Non-vacuity.** `epsMCA_pole_ceiling_galoisField` instantiates the rate-1/2 theorem at
  `F = GaloisField p0 6` over `ZMod p0`, with the domain `{0, …, 2^30−1} ⊂ 𝔽_{p0}`. `p0_prime` is
  proved by `norm_num`.
- **Scope.** These are first-failure upper bounds (failure) for this field only. They say
  nothing about prime fields. The statement uses plain `ε_MCA`; the interleaved width-`m`
  version follows from in-tree `epsMCA_interleaved_eq`, not restated here.

### 8.3 The index-≤4 wall, compiled [L]

- `_S16L21ConstantIndexWall.lean`, theorem `dcEnergyBound_constIndex_le_four`. For a finite
  field `F`, a primitive `ψ`, `χ` of order `2 ≤ m ≤ 4` and `|F| ≥ 16`, it proves
  `DCEnergyBound (Gchi χ) r` for every `r`.
- It composes in-tree `eta_constIndex_norm_le`, in-tree `orderOf_mul_card_Gchi`, and the
  first-round `constIndex_bound_sq_le_three` and `dcEnergyBound_of_normSq_le_three`. Axiom-clean.
- **Field.** It is a statement about the field in which `G_χ` is a subgroup: the base field
  `𝔽_{p0}` for `μ_{2^30}` (index 3). It is false over `𝔽_{p0^e}`, `e ≥ 2`
  (`not_dcEnergyBound_of_subfield`). It says nothing about the production prime fields
  (index `≈ 2^128`).
- The in-tree moment tower `_BGKConstIndexMomentTower.rEnergy_constIndex_le` gives every depth
  with constant `M_m`. The new point is only that `M_m ≤ 3|G_χ|` closes it into `DCEnergyBound`
  when `m ≤ 4`.

### 8.4 Which fields have the lowest first-failure threshold? [P] + [X]

`s16_l21_field_classes.py` and `_out_s16_l21_field_classes.txt`. The setting is `n = 2^30`,
tolerance `2^{-128}`, and the four rates. The sponsor scope is `|F| < 2^256` with a smooth
domain of length `2^30`, so `2^30 | |F| − 1`. Fields with `|F| < 2^128` (budget 0) are excluded:
there a single bad scalar fails.

**Field classes.**
- (a) Prime fields `𝔽_p` with `2^30 | p − 1`.
- (b) Extension fields whose domain lies in a proper subfield `K`:
  - `K = 𝔽_p`, `2^30 | p − 1`: `p0 = 3·2^30+1` (`e ≤ 8`, since `p0^8 = 2^{252.7}`); Goldilocks
    (`e ≤ 4`); any prime `≡ 1 mod 2^30` below `2^128` (`e ≥ 2`);
  - `K = 𝔽_{M31²}` (2-adicity 32), giving `M31^6` and `M31^8`.
  - BabyBear and KoalaBear cannot host `μ_{2^30}` in a subfield.
- (c) Extension fields whose domain lies in no proper subfield, e.g. BabyBear⁸ (2-adicity
  exactly 30 first at `e = 8`). No base-list shortcut exists there: the code is not an extension
  code.

**MCA ceilings** (first failing error count is at most this). The field-generic Lean ceilings
apply to every class. The CS25 evaluation applies only to class (b).

| field | class | `log₂|F|` | 1/2 | 1/4 | 1/8 | 1/16 | source |
|---|---|---:|---:|---:|---:|---:|---|
| any, `|F| < 2^256` | all | — | 520,093,680 | 792,723,457 | 926,941,185 | 1,000,341,505 | Lean, field-generic (`production_all`, `SponsorPaddedDeepMca.production`) |
| prime, `P_BLS ≤ p` | (a) | 254.9–256 | 520,093,677 (written); 520,093,656 for `p < 2^255` (Lean) | 792,723,457 | 926,941,185 | 1,000,341,505 | full-prize-review |
| designated prime 1 (budget `2^30`) | (a) | ≈158 | **313,174,699** | **480,946,859** | **536,870,912** (exact) | **536,870,912** (exact) | Lean, that field and domain (`DesignatedPrimeJohnson.first_four`) |
| designated prime 2 (budget `2^31`) | (a) | ≈159 | 369,098,752 | 553,648,128 | 679,477,248 | 715,827,882 (exact) | full-prize-review |
| `𝔽_{p0^e}`, `e = 5..8` | (b) | 157.9–252.7 | **502,974,251+(e−5)** | **776,368,174+(e−5)** | **919,327,035+(e−5)** | **993,615,004..008** | CS25 [P certified]; `e = 6` also [L] at 503,054,336 / 776,470,528 / 919,601,152 / 993,787,904 |
| `M31^6`, `M31^8` (`K = M31²`) | (b) | 186, 248 | 519,565,482 / 519,565,483 | 790,899,889 / 790,899,890 | generic | generic | CS25 [P] |
| Goldilocks³, Goldilocks⁴ | (b) | 192, 256 | generic | 791,360,786 / 791,360,787 | generic | generic | CS25 [P] |
| `𝔽_{p^e}`, `p ≈ 2^80` or `2^126` | (b) | 160–252 | generic | generic | generic | generic | CS25 above generic (523.5M–528.4M at 1/2) |
| BabyBear⁸ | (c) | 247.3 | generic | generic | generic | generic | no subfield shortcut |

**Published floors.** Entries are lower bounds on the first failing error count. For the [X]
rows I add one to the last certified-safe count that the probe prints. The field-generic floors are evaluated
here at the stated field sizes. "Johnson-range" is ABF26 Thm 4.12 = BCHKS25 Thm 4.6, with the
best admissible `m`. "UDR" is ABF26 Thm 4.9.1 = BCIKS20 Thm 1.4 (`ε ≤ n/|F|` below `(1−ρ)/2`).

| field size | 1/2 | 1/4 | 1/8 | 1/16 | source |
|---|---:|---:|---:|---:|---|
| any field, `|F| ≈ 2^158` (`𝔽_{p0^5}`, designated primes) | none for `𝔽_{p0^5}` (`n/|F| = 2^{-127.9}`); UDR 268,435,456 at `|F| ≥ 2^158` | none / 402,653,184 | none / 469,762,048 | none / 503,316,480 | [X] evaluated |
| any field, `|F| ≈ 2^186–2^192` (`M31^6`, `p0^6`, Goldilocks³) | 305.5M–310.6M | 529.0M–533.5M | 687.1M–691.2M | 799.2M–802.7M | [X] Johnson-range |
| any field, `|F| ≥ 2^221` | 314.4M–314.5M (Johnson `n(1−√ρ) = 314.5M`) | 536.8M–536.9M | 694.1M | 805.3M | [X] Johnson-range |
| prime, `P_BLS ≤ p < 2^256` | 334,353,221 (Lean); 344,548,886 (written) | 576,305,478 / 588,118,973 | 739,279,042 / 751,767,825 | 847,907,947 / 860,045,825 | `PositiveJetMca.production` (`ZMod p` only); full-prize-review |
| designated primes 1 / 2 | 268,435,457 / 314,030,001 | 447,392,428 / 536,020,001 | exact / 671,088,640 | exact / exact | full-prize-review |

**Answer, per rate, from published ceilings only.**
- **At small budgets (`|F| ≈ 2^158`):** the lowest published MCA ceilings are the designated
  prime field's: 313,174,699 / 480,946,859 / 536,870,912 / 536,870,912. That is well below the
  CS25 values for `𝔽_{p0^5}` at the same size (502.97M / 776.37M / 919.33M / 993.62M). Lead 3 asks
  whether those constructions transfer to `𝔽_{p0^5}`; it is not settled here.
- **At large budgets (`|F| ≳ 2^186`), the sponsor's upper range:** the lowest published MCA
  ceilings at **every** rate are class (b) with base `𝔽_{3·2^30+1}`. They are 17.1M / 16.4M /
  7.6M / 6.7M errors below the field-generic and `P_BLS`-prime ceilings, and kernel-checked at
  `e = 6`.
  - `M31²`-based and Goldilocks-based fields improve on the generic ceilings only at rates 1/2
    and 1/4 (M31) or only at 1/4 (Goldilocks), by 0.53M / 1.82M and 1.36M.
  - Bases of 80 bits or more and class (c) fields have only the generic ceilings.
  - Among class (b), the smaller the base field, the lower the ceiling. `p0` is the smallest
    admissible prime base.
- **Floors.** Above Johnson, proven MCA floors exist only for prime fields, in two forms: the
  `P_BLS ≤ p` Lean/written floors and the designated-prime brackets. Extension fields (classes b
  and c) have only the published field-generic floors: UDR, and Johnson-range when `|F|` is large
  enough. `𝔽_{p0^5}` has neither.
- **So the prime-field bracket table in `full-prize-review.md` (`P_BLS ≤ p < 2^256`) is one row
  of a field-dependent answer.** At the same field size, an extension field with base
  `𝔽_{3·2^30+1}` provably fails MCA tens of millions of errors earlier at rates 1/2 and 1/4.
  Smaller fields fail far earlier. The first failure is a function of (field class, budget,
  rate), not of the rate alone.

## Artifacts

- `ArkLib/Research/ProximityGap/Frontier/_S16L21ExtensionFieldBaseDomain.lean`: the first-round
  [L] theorems.
- `ArkLib/Research/ProximityGap/Frontier/_S16L21ConstantIndexWall.lean`: the index-≤4 wall
  (`dcEnergyBound_constIndex_le_four`).
- `ArkLib/Research/ProximityGap/Frontier/_S16L21PoleLineCeiling.lean`: the pole-line count and
  the kernel-checked ceilings.
- Every theorem has `#print axioms` = `[propext, Classical.choice, Quot.sound]`, no `sorry`, no
  `native_decide`; the forbidden-token gate and the admission check pass.
- Build note: the two new files import modules with no olean on the shared worktree
  (`ConstantIndexGaussSumBound`, `GaussSumNorm`, `_R16UnconditionalIncidenceBound`,
  `FarCosetExplosion`, `HammingBallVolume`, …). I compiled those with `lake env lean -o` into a
  private directory (`~/l21work/olean`, lane 20's method) and checked the files with the
  `pg-iterate` gates against it. No Lake build was run.
- Probes: `s16_l21_certified_ceilings.py` (certified ceilings, §8.1), `s16_l21_field_classes.py`
  (§8.4), `s16_l21_extension_brackets.py` (first-round float evaluation, superseded for the
  integers), `s16_l21_cs25_pole_line.py`, `s16_l21_cubic_periods.py`, each with its `_out_` file.

