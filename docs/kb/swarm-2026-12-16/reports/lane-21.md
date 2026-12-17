STATUS: EXHAUSTED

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
   `≤ 4` (`constIndex_bound_sq_le_three` plus in-tree `eta_constIndex_norm_le`; that last
   composition step is not compiled, see §4). [P] The exact cubic Gauss periods give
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
   character effect. With `p = 3·2^30 + 1` and `e = 5…7`, it puts the MCA first failure at
   **≤ 502,974,251** errors at rate 1/2, and at ≤ 776,368,174 / 919,327,035 / 993,615,004 at
   rates 1/4, 1/8, 1/16 (n = 2^30). That is 17.1M errors (1.6% of n) **below** the field-generic
   Lean ceiling 520,093,680 (`McaPoleProduction.production_all`). At Goldilocks `e = 3, 4` the
   same bound is weaker than the field-generic ceiling at rate 1/2 (520,105,504 > 520,093,680).
5. **Decoupling.** At `𝔽_{(3·2^30+1)^e}` the base-field analytic wall is true (item 2), yet `δ*`
   sits strictly below every prime-field upper bracket (item 4). For extension fields with a
   base-field domain, the Gauss-period wall does not pin `δ*`. The base list size does.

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
  `m`, `‖η_b‖ ≤ ((m−1)√q+1)/m`) plus `|G_χ| = (q−1)/m` gives `WallHolds` for every subgroup of
  index ≤ 4. **Not compiled.** `ConstantIndexGaussSumBound` has no built olean on the shared
  worktree, and building was out of bounds; I also did not prove `card (Gchi χ) = (q−1)/m`.
  Status [A], one step from [L].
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

| rate | Johnson (floor, any field) | (A) ceiling, field-generic Lean (main) | (A) ceiling CS25, `p=3·2^30+1`, `e=5..7` | (B) ceiling, base Elias, same field | Goldilocks³ (A) CS25 |
|---|---|---|---|---|---|
| 1/2 | `n(1−√ρ)` = 314.5M | 520,093,680 (`production_all`) | **502,974,251** | 502,973,390 | 520,105,504 (weaker) |
| 1/4 | 536.9M | prime-field table only | **776,368,174** (main prime: 792,723,457) | 776,367,361 | 791,360,786 |
| 1/8 | 694.1M | prime-field table only | **919,327,035** (main prime: 926,941,185) | 919,326,371 | 929,995,159 (weaker) |
| 1/16 | 805.3M | prime-field table only | **993,615,004** (main prime: 1,000,341,505) | 993,614,487 | 1,000,613,005 (weaker) |

- **Ceilings.** For extension fields with a small base prime, the binding ceiling is the
  base-field Elias / CS25 radius, ≈ `1 − ρ − h(δ)/log₂ p`. It is already in the literature
  (CS25 Thm 3 [X, proof read]; ABF26 Tables 4/6 for KoalaBear). The new content here is its
  evaluation at the only `n = 2^30` base prime and its comparison with the main-line ceilings.
  - At 31-bit bases (BabyBear `n = 2^27`, KoalaBear `n = 2^24`) the analogous ceilings sit at
    0.4677–0.4678 (rate 1/2).
  - At Goldilocks, CS25 lies above the main-line numbers at rates 1/2, 1/8 and 1/16. Only the
    rate-1/2 main-line number is known field-generic (Lean `production_all`). At rate 1/4, CS25
    (791.36M) is below the prime-field table's 792.72M, but I did not check whether that table
    entry is field-generic.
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

1. (~25%, modest value) **Lean the CS25 Theorem 3 count at production** for `𝔽_{(3·2^30+1)^6}`.
   That would make the 502,974,251 rate-1/2 ceiling a kernel-checked first-failure upper bound
   for that field. The second-moment argument is elementary but long.
2. (~10%) **Compose and compile** the index-≤4 wall: needs the `ConstantIndexGaussSumBound`
   olean and `card (Gchi χ) = (q−1)/m`. Low mathematical value: the wall is already
   [L]-conditional on the in-tree bound.
3. (~5%) **Extension-field (A) floor above Johnson.** Port a main-line field-generic safety proof
   to characteristic ≈ `2^{31.6}`. Unknown which main-line floors survive small characteristic.
4. (<1%) Nothing here transfers to the prime-field (C) wall. `𝔽_p` has no subfields, and
   lane 10 shows any proof of (C) must use primality.

## Artifacts

- `ArkLib/Research/ProximityGap/Frontier/_S16L21ExtensionFieldBaseDomain.lean`: all [L] theorems
  above, each with `#print axioms` giving `[propext, Classical.choice, Quot.sound]`, no `sorry`.
  `scripts/pg-iterate.sh` ✅.
- `scripts/probes/s16_l21_extension_brackets.py` and `_out_s16_l21_extension_brackets.txt`.
- `scripts/probes/s16_l21_cs25_pole_line.py` and `_out_s16_l21_cs25_pole_line.txt`.
- `scripts/probes/s16_l21_cubic_periods.py` and `_out_s16_l21_cubic_periods.txt`.
