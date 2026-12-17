# δ* — the Grand List-Decoding box (ABF26 Challenge 2): definitions pinned, per-route provable δ, Lean floor (2026-09-06)

Lane `grand-ld-box` (Fable swarm 2026-09-06, tracker #164).  Classification (dossier §6
categories): **unconditional components** — one new axiom-clean Lean file
(`ArkLib/Research/ProximityGap/Frontier/_FBGrandLDBox.lean`, 11 theorems: the `m`-independent Johnson
bound for interleaved codes, the ABF26 list sandwich, the Reed–Solomon instantiation, the four
prize rates at `n = 2^30` and the better.codes shape at `n = 2^18`); **conditional reduction** —
the paper-rigorous T5.3 + [GGR11] bridge Challenge 1 ⇒ Challenge 2 (§3); **computational
evidence** — Elias / [KKH26] ceilings at prize field sizes (§2.2); **refutation/no-go** —
Kopparty-scale lists vs. the budget, and the direction of the LD⇔MCA transfers (§2.3, DISPROOF_LOG
2026-09-06); **open residuals** — named in §4.  Not an exact pin.  Production Challenge 2 remains
**OPEN**: for the LIST quantity the entire window `(1 − √ρ, ≈ 1 − ρ)` is unresolved at every
rate.  Nothing here touches the character-sum CORE.

Question answered: what is the best δ at which `|Λ(C^{≡m}, δ)| ≤ 2^{-128}·|F|` is *provable by a
complete rigorous argument today* for smooth-domain RS at rates `1/2, 1/4, 1/8, 1/16`,
`|F| < 2^256`, `n ≤ 2^30`, constant `m`; which piece of it is a Lean theorem; and what is the
smallest missing lemma on each route.

## 0. Executive summary

1. **Definitions (§1).**  `|Λ(C', δ)| := max_f #{g ∈ C' : Δ(f, g) ≤ δ}` is a *maximum list
   size* (ABF26 Def. 2.8); `C^{≡m}` is the `m`-interleaved code over the alphabet `F^m` with
   *column* distance (Def. 2.9).  The Challenge-2 budget `|Λ(C^{≡m}, δ)| ≤ ε*|F|` is a list-size
   bound, **not** a bad-parameter count.  It is the second term of the toy-protocol soundness
   error `ε_mca(C, δ) + |Λ(C^{≡2}, δ)|/|F| + (1−δ)^t` (ABF26 Lemma 6.8).
2. **Per-rate bracket (§2).**  Floor = the exact finite Johnson radius, for EVERY constant `m`,
   Lean-proved (`prize_rate_*`): rate 1/2 `δ_J = 314491699/2^30 ≈ 0.292893`, rate 1/4 `1/2`,
   rate 1/8 `694116762/2^30 ≈ 0.646447`, rate 1/16 `3/4`, each with list `≤ 2^31`, hence the
   budget holds for `|F| ≥ 2^159`.  Ceiling = Elias volume bound on the base code transported
   through the sandwich `|Λ(C)| ≤ |Λ(C^{≡m})|` (paper-rigorous; numbers computational):
   `δ*_LD ≤ 1 − ρ − H₂(δ)/log₂|F|` — e.g. rate 1/2: `≤ 0.4961` at `|F| = 2^256`, `≤ 0.4940` at
   `|F| = 2^168`.  Bracket at rate 1/2, `|F| = 2^256`: **`[0.29289, 0.49610]`**.
3. **No route gives a list bound beyond Johnson at the prize budget today (§2, §3).**
   (i) Johnson/GS is exactly the floor.  (ii) Interleaving adds nothing: [Jo26] Thm 4.7 is an
   `ε_mca` *equality*, [GGR11] Lemma 2.10 transfers *base* lists with exponent
   `r = ⌈log₂(δ/(δ_min − δ))⌉ ≥ 1`, and no beyond-Johnson base list bound exists for smooth RS at
   prize scale.  (iii) Hidden-derivative interpolation + [Kop15] root finding yields lists
   `≤ q^{4d+6} ≥ q^6 ≫ 2^{-128}q` — fatal as a black box; the counting-face thresholds
   (`δ = 0.338` at rate 1/2) are interpolant-*existence* thresholds, and PR #122's ledger bounds
   bad *seeds* (Challenge 1), not lists.  (iv) T5.1 ([GCXK25]) runs LD ⇒ MCA with a √-loss —
   the wrong direction for Challenge 2.  The live direction is **T5.3 ([CS25])**: CA at `(k, δ)`
   with error `ε` gives `|Λ(RS_{k+1}, δ)| ≤ ⌈|F|ε/(1−η)⌉`, *no radius loss*; with Lemma 2.10 (`r = 1`
   for `δ ≤ 2δ_min/3`) this makes Challenge 2 at `(ρ, δ)` a consequence of Challenge 1 at
   `(ρ − 1/n, δ)` with error `ε*/4`, for `δ ≤ 2(1−ρ)/3` (rate 1/2: `δ ≤ 1/3`).  Challenge 2 is
   downstream of Challenge 1 in that band; nothing flows the other way.
4. **Smallest missing lemmas (§4).**  Floor: none (Lean).  Ceiling in Lean: an Elias-type
   `Lambda` lower bound (not in-tree in `Lambda` form) composed with `Lambda_le_Lambda_interleave`.
   Conditional bridge in Lean: CS25 "Claim 3" (`hClaim3` residual of
   `rs_epsCA_implies_lambda_extended_cs25_of_residuals`) and [GGR11] Lemma 2.10 (not in-tree; the
   in-tree upper sandwich is only `|Λ(C)|^m`).  Unconditional beyond-Johnson: a root-count lemma
   `#{P : deg P < k, Q(X, P, P^{[1]}, …, P^{[d]}) = 0} ≤ poly(n)` for hidden-derivative
   interpolants — open, and not claimed by TR26-164.

## 1. Definitions, verbatim structure (ABF26 ePrint 2026/680 rev. 3, 2026-07-06)

Source: `pdftotext` of the rev. 3 PDF (fetched 2026-09-06); treated as data.

* **Def. 2.3.** `Δ_T(f, g) = Pr_{i←T}[f(i) ≠ g(i)]`; `Δ(f, C) = min_{g∈C} Δ(f, g)`.
* **Def. 2.8 (list).** `Λ(C, δ, f) := {g ∈ C | Δ(f, g) ≤ δ}` and
  `|Λ(C, δ)| := max_f |Λ(C, δ, f)|`.  So `|Λ(·)|` is a natural number (a maximum over received
  words), monotone in `δ`.
* **Def. 2.9 (interleaving).** `C^{≡m} := {(u_1, …, u_m) | ∀ i, u_i ∈ C} ⊆ (Σ^m)^n`: an
  `m × n` matrix whose rows are codewords, read as a length-`n` word over `Σ^m`.  Column `i` is
  an error iff *some* row disagrees there.  Stated right after: for all `m`, `δ`,
  `|Λ(C, δ)| ≤ |Λ(C^{≡m}, δ)| ≤ |Λ(C, δ)|^m`.
* **Lemma 2.10 ([GGR11]).** `δ ∈ [0, δ_min(C))`, `η := δ_min(C) − δ`, `b := ⌈δ_min(C)/η⌉`,
  `r := ⌈log₂(δ/η)⌉`, `m ≥ 1`: `|Λ(C^{≡m}, δ)| ≤ C(b+r, r) · |Λ(C, δ)|^r`.  The factor is
  independent of `m` but "grows exponentially when `δ → δ_min`" (§7).  `r = 1` iff
  `δ ≤ 2δ_min/3` (rate 1/2: `δ ≤ 1/3`, factor `C(b+1,1) = b+1 ≤ 4`).
* **Def. 2.11–2.13.** `RS[F, L, k]`, `δ_min = 1 − ρ + 1/n` (MDS); `L` smooth = multiplicative
  coset of a subgroup of 2-power order; `IRS[F, L, k, s] := (RS[F, L, k/s])^{≡s}`.
* **The Grand List Decoding Challenge (§1, verbatim structure).** "We are given a Reed–Solomon
  code `C` as in the grand MCA challenge [smooth `L`, `ρ ∈ {1/2, 1/4, 1/8, 1/16}`]. For a given
  `ε*`, say `ε* = 2^{-128}`, and a constant `m`, determine the largest `δ*_C ∈ [0, 1]` such that
  `|Λ(C^{≡m}, δ*_C)| ≤ ε*·|F|`, assuming `|F|` is sufficiently large so that such a `δ*_C`
  exists."  Resolving it "requires specifying a `δ*_C` along with a proof that for all
  `δ > δ*_C` we have `|Λ(C^{≡m}, δ)| > ε*·|F|`"; "we do not need an efficient list decoding
  algorithm".  Parameter box shared with Challenge 1: `k ≤ 2^40`, `|F| < 2^256`.
  Quantifier structure of the budget:
  `∀ f ∈ (F^m)^n : #{(g_1..g_m) ∈ C^m : #{i : ∃ j, g_j(i) ≠ f_i(j)} ≤ δn} ≤ 2^{-128}|F|`.
* **Def. 3.1 / Thm 3.2 ([Joh62]).** `J_{q,ℓ}(δ) = (1 − 1/q)(1 − √(1 − (q/(q−1))·((ℓ−1)/ℓ)·δ))`;
  for any `C ⊆ Σ^n`, `|Σ| = q`: `|Λ(C, J_{q,ℓ}(δ_min(C)))| ≤ ℓ`.  **Cor. 3.3** (MDS, "which
  include the important class of interleaved Reed–Solomon codes"):
  `|Λ(C, 1 − √ρ − η)| ≤ 1/(2η√ρ)`.
* **Lemma 3.7 ([Eli57]).** `|Λ(C, δ)| ≥ Vol_q(δ, n)/q^{n−k}`;  **Cor. 3.8:**
  `≥ q^{n(ρ − 1 + H_q(δ))}/√(8nδ(1−δ))`.  **Thm 3.9 ([ST20]):** `|Λ(C, δ)| ≤ ℓ ⇒ δ ≤ ℓ(1−ρ)/(ℓ+1)`.
* **Cor. C.6 / C.7 ([KKH26], smooth `L`, field-independent).** `n = m·s`, `1 ≤ r < s`:
  C.6: `(r−1)m < k ≤ rm ⇒ |Λ(C, δ_min − (rm − k + 1)/n)| ≥ C(s, r)`;
  C.7 (antipodal, `s` even): `(r−2)m < k ≤ rm ⇒ ≥ C(s/2, r/2)` (`r` even) or
  `C(s/2 − 1, (r−1)/2)` (`r` odd).  At `k = ρn` exactly, C.6 only bites at `δ = 1 − ρ`
  (capacity); C.7 with `r = ρs + 1` bites at `δ = 1 − ρ − 1/s`.
* **Def. 4.3 (MCA).** `ε_mca(C, δ) := max_{f_1,f_2} Pr_γ[∃ S, |S| ≥ (1−δ)n :
  Δ_S(f_1 + γf_2, C) = 0 ∧ Δ_S((f_1, f_2), C^{≡2}) > 0]`.  `C^{≡2}` enters MCA only through the
  joint (column) agreement clause; the list `|Λ(C^{≡m}, δ)|` never appears in `ε_mca`.
* **Thm 4.7 ([Jo26]).** `ε_mca(C^{≡t}, δ) = ε_mca(C, δ)` — MCA only; no list statement.
* **Lemma 4.16.** `ε_mca(C, δ) ≥ min{⌊δn⌋/|F|, 1}` for `δ < δ_min` (two-word construction).
* **Thm 5.1 ([GCXK25]).** `|Λ(C, δ)| ≤ L ⇒ ε_mca(C, 1 − √(1 − δ + η)) ≤ (L²δn + 1/η)/|F|`.
  Direction: **LD ⇒ MCA**, radius shrinks by the Johnson map.
* **Thm 5.2 ([BCHKS25]).** `ε_ca(C, δ + 2/n, 1 − ρ − 1/n) < 1/(2n) ⇒ |Λ(C, δ)| < |F|`.
  Direction: CA ⇒ LD, but the conclusion `< |F|` is `2^128` too weak for the budget.
* **Thm 5.3 ([CS25]).** `C = RS[F, L, k]`, `C⁺ = RS[F, L, k+1]`, `δ ∈ (0, δ_min(C))`,
  `η ∈ [0, 1)`: `ε_ca(C, δ) ≤ η(1/k − n/(k|F|)) ⇒ |Λ(C⁺, δ)| ≤ ⌈|F|·ε_ca(C, δ)/(1−η)⌉`.
  Direction: **CA ⇒ LD, same radius**, code dimension shifts by one.  In-tree as
  `CodingTheory.rs_epsCA_implies_lambda_extended_cs25_of_residuals` (honest reduction; residual
  `hClaim3` = CS25's deep-hole/Schwartz–Zippel count).
* **§6.4 tables (rev. 3).** The published attack numbers `δ* ≈ 0.468` (Elias, Table 4) and
  `≈ 0.492` (antipodal KKH, Table 5) are for `F = KoalaBear^6` (`|F| ≈ 2^186`) and use the
  *base-field* code `RS[B, L, k/s]`, `|B| = 2^31`, through Lemma 2.21 — the extension-field
  trick.  They do **not** transfer to a prime field `|F| ≈ 2^256`; the honest ceilings there are
  the ones in §2.

## 2. Per-route table: provable δ for `|Λ(C^{≡m}, δ)| ≤ 2^{-128}|F|`, `n = 2^30`

Evidence classes: **L** = Lean theorem in this worktree (axiom-clean); **P** = paper-rigorous
(cited theorem, transcribed, not formalized); **C** = computational (exact integer/bignum or
float scan, reproducible via §6); **H** = heuristic.

### 2.1 Floors (lower bounds on `δ*_LD`), valid for every constant `m`

| rate | `k` | `a_J = ⌊√(n(k−1))⌋+1` | `δ_J = 1 − a_J/n` | cap `n²/(a_J² − n(k−1))` | field needed | class |
|---|---|---|---|---|---|---|
| 1/2  | 2^29 | 759250125 | `314491699/2^30 = 0.292893219…` | 1064726030 (`2^29.99`) | `|F| ≥ 2^158` | **L** `prize_rate_half`, `prize_rate_half_budget` |
| 1/4  | 2^28 | 2^29      | `1/2` exactly                   | 2^30                    | `|F| ≥ 2^158` | **L** `prize_rate_quarter` |
| 1/8  | 2^27 | 379625062 | `694116762/2^30 = 0.646446610…` | 1655569210 (`2^30.62`) | `|F| ≥ 2^159` | **L** `prize_rate_eighth` |
| 1/16 | 2^26 | 2^28      | `3/4` exactly                   | 2^30                    | `|F| ≥ 2^158` | **L** `prize_rate_sixteenth` |

`1 − √ρ` for comparison: `0.292893219, 0.5, 0.646446609, 0.75`.  The floor is the exact finite
Johnson radius (`δ_J ≥ 1 − √ρ` because `δ_min = 1 − ρ + 1/n`); at rates 1/4 and 1/16 the
Johnson radius itself is rational and certified with list `≤ n`.  The theorem behind every
row is `Lambda_rs_interleave_le`: for ANY injective domain (smoothness unused), any `k, a` with
`n(k−1) < a²`, any `κ`, `|Λ(RS^{≡κ}, δ)| ≤ n²/(a² − n(k−1))` whenever `δn + a ≤ n`.  General
`n`: at `n = 2^18` (better.codes koalaIRS12 shape) `δ_J = 76780/2^18 ≈ 0.2928925`, cap
`204356` (`koala_rate_half`); at `n = 2^41` (the `k ≤ 2^40` limit, rate 1/2) cap `2^40.5`, so the
budget needs `|F| ≥ 2^168.5` — inside `|F| < 2^256` at every admissible `n` (**C**).
Smaller fields trade radius for slack: at `|F| = 2^140`, rate 1/2, `n = 2^30`, the cap must be
`≤ 2^12`, i.e. `a ≈ a_J + 2^17.5`, `δ ≈ δ_J − 2^{-12.5}` (**C**).

Why there is no `m`-loss (the content of `Lambda_interleave_le`): two distinct interleaved
codewords differ in some row `j`, so their column-agreement set is inside the row-`j` agreement
set, of size `≤ k − 1`; the second-moment (Johnson) inequality
`|L|·(a² − n(k−1)) ≤ n²` (`ArkLib.JohnsonList.johnson_list_bound`) then applies verbatim over the
alphabet `κ → F`.  This is sharper than Lemma 2.10 (factor `≥ 4` at the Johnson radius, rate
1/2) and than the `^m` sandwich.

### 2.2 Ceilings (upper bounds on `δ*_LD`), `n = 2^30`

Every list *lower* bound for the base code is a ceiling for Challenge 2 through
`Lambda_le_Lambda_interleave` (**L**).  Ceilings are of the form "for `δ ≥ δ_E`, some received
word has `|Λ| > 2^{-128}|F|`".

| rate | Elias, `|F| = 2^168` | Elias, `|F| = 2^256` | KKH C.7 (field-indep.), `|F| = 2^256` | capacity `1 − ρ` |
|---|---|---|---|---|
| 1/2  | 0.49405 | 0.49610 | 0.49805 (`s = 2^9`, list `2^250.7`) | 0.5 |
| 1/4  | 0.74513 | 0.74682 | 0.74805 (`s = 2^9`, `2^203`) | 0.75 |
| 1/8  | 0.87171 | 0.87286 | 0.87402 (`s = 2^10`, `2^274`) | 0.875 |
| 1/16 | 0.93545 | 0.93617 | 0.93652 (`s = 2^10`, `2^169`) | 0.9375 |

Elias (Lemma 3.7 + `Vol_q(δ,n) ≥ C(n,⌊δn⌋)(q−1)^{⌊δn⌋}`): crossing at
`n(δ − 1 + ρ) + log_q C(n, δn) > 1 − 128/log₂q`, i.e. `δ_E ≈ 1 − ρ − H₂(δ)/log₂|F|` (**P** for
the inequality, **C** for the numbers; float scan at step `10^{-5}`, consistent with the closed
form to `10^{-5}`).  It holds for every evaluation domain, so it cannot be tight for smooth
domains in general.  Applying Elias directly to `C^{≡m}` (alphabet `|F|^m`) is *weaker*
(rate 1/2, `2^256`: `0.49805` at `m = 2`, `0.49903` at `m = 4`) — the sandwich through the
base code is the right ceiling.  The ST20 generalized Singleton ceiling with `ℓ = 2^{128}` is
`(1 − ρ)(1 − 2^{-128})`, weaker still.  KKH C.7 is smooth-specific but needs
`C(s/2, ⌈ρs⌉/2-ish) > 2^128`, forcing `s ≥ 2^9` and a loss of only `1/s`.

### 2.3 Route audit (what each route proves for the LIST quantity)

| route | what it gives for `|Λ(C^{≡m}, δ)|` | prize-budget verdict | class |
|---|---|---|---|
| (i) Johnson / GS (Thm 3.2, Cor. 3.3; in-tree `JohnsonListBound`, S2 discharge) | `≤ n²/(a² − n(k−1))` at `δ ≤ δ_J`, all `m` | **floor of §2.1; nothing beyond `1 − √ρ`** | L |
| (ii) interleaving results: [Jo26] Thm 4.7 (`epsMCA_interleaved_eq`), `InterleavingStabilityMCA*`, `Jo26InterleavingBound` (generator-MCA), [GGR11] 2.10 | MCA equality / MCA generator bound — no list content; 2.10 transfers base lists with `|Λ(C)|^r`, `r = ⌈log₂(δ/η)⌉` | **no beyond-Johnson list bound; transfer cost `b+1 ≤ 4` for `δ ≤ 2δ_min/3`, `r ≥ 2` above** | P |
| (iii) hidden-derivative interpolation (TR26-164, PR #122, `_HDd*`) + [Kop15] Thm 4.3 | interpolant exists at counting-face `δ` (rate 1/2: `0.338` at `d = 12`); roots `≤ q^{4d+6}` | **fatal: `q^{4d+6} ≥ q^6 > 2^{-128}q` for all `q, d`**; the `d = 1` ledger certifies `ε_mca` (bad seeds) at `δ ≈ 0.309`, not lists | P/C |
| (iv-a) T5.1 [GCXK25] LD ⇒ MCA | consumes a list bound, produces `ε_mca` at `1 − √(1−δ+η)` | **wrong direction for Challenge 2** (and √-wall for Challenge 1, HDD note §4.5) | L (honest reduction in-tree) |
| (iv-b) T5.2 [BCHKS25] CA ⇒ LD | `|Λ(C, δ)| < |F|` | `2^128` short of the budget | P |
| (iv-c) T5.3 [CS25] CA ⇒ LD, same radius | `|Λ(RS_{k+1}, δ)| ≤ ⌈|F|ε_ca(RS_k, δ)/(1−η)⌉` | **the live bridge**: Challenge 1 at `(k, δ, ε*/4)` ⇒ Challenge 2 at `(k+1, δ)` for `δ ≤ 2δ_min/3` (via 2.10 with `r = 1`); today Challenge 1 is only known at Johnson (all rates) and at `≈ 0.309` (rate 1/2, `|F| ≈ 2^250`, PR #122 ledger read parametrically — computational, not a Lean theorem of this repo) | P (in-tree residual `hClaim3`) |
| (v) [Jo 2026/1432] shortening | `O_{r,h}(K^6)` bad parameters, `h` integer steps past Johnson; "no claim about list decoding" | not a list statement; via T5.3 it would give `|Λ(RS_{k+1})| = O(K^6)` a few positions past Johnson (`O(1/n)` relative gain) | P |
| (vi) random-puncturing (Thm 3.6/4.15) | capacity for random `L` | explicit smooth `L` not covered; derandomization open (ABF26 §7) | P |

## 3. The honest "best provable partial result for Challenge 2" and its proof

**Theorem (Challenge-2 floor, all rates, all constant `m`; Lean).**  Let `F` be a finite field,
`L ⊆ F` any set of `n = 2^30` distinct points (smoothness not needed), `k = ρn`,
`C = RS[F, L, k]`, and let `a_J, δ_J, cap` be as in §2.1.  Then for every `m ≥ 1`
`|Λ(C^{≡m}, δ_J)| ≤ cap ≤ 2^31`, hence `|Λ(C^{≡m}, δ_J)| ≤ 2^{-128}|F|` whenever `|F| ≥ 2^159`.
In particular `δ*_LD(C, m) ≥ δ_J ≥ 1 − √ρ` at every prize rate.
*Proof.*  `Lambda_rs_interleave_le` + `norm_num` on the four numeral rows.  The general step:
for any received `f ∈ (F^m)^n`, the list `Λ(C^{≡m}, δ_J, f)` consists of interleaved codewords
each agreeing with `f` on `≥ a_J` columns (`agree_ge_of_mem_closeCodewordsRel`); distinct ones
agree pairwise on `≤ k − 1` columns (`exists_row_ne_of_ne` + `rsCode_pairwise_agreeSet_card_le`);
Johnson's second-moment inequality bounds the list by `n²/(a_J² − n(k−1))` since
`n(k−1) < a_J²` (`interleave_list_card_le`). ∎

**Theorem (Challenge-2 ceiling, paper-rigorous).**  For `δ ≥ δ_E(ρ, |F|)` of §2.2,
`|Λ(C^{≡m}, δ)| ≥ |Λ(C, δ)| ≥ Vol_{|F|}(δ, n)/|F|^{n−k} > 2^{-128}|F|`, so `δ*_LD ≤ δ_E`.
*Proof.*  Lemma 3.7 (averaging over received words) and `Lambda_le_Lambda_interleave`. ∎

**Theorem (conditional bridge Challenge 1 ⇒ Challenge 2, paper-rigorous).**  Fix `ρ`, `n`,
`δ ≤ 2(1 − ρ)/3`, `η := 2^{-96}`.  If `ε_mca(RS[F, L, k−1], δ) ≤ ε*/4` for `k = ρn` and
`|F| ≥ 2^{129}`, then `|Λ(RS[F, L, k]^{≡m}, δ)| ≤ ε*|F|` for every `m ≥ 1`.
*Proof.*  `ε_ca ≤ ε_mca` (Fact 4.5); the T5.3 side condition `ε*/4 ≤ η(1/(k−1) − n/((k−1)|F|))`
holds for `k ≤ 2^40`; T5.3 gives `|Λ(RS_k, δ)| ≤ ⌈|F|ε*/(4(1−η))⌉`; Lemma 2.10 with
`δ ≤ 2δ_min/3` gives `r = 1`, `b = ⌈δ_min/(δ_min − δ)⌉ ≤ 3`, factor `b + 1 ≤ 4`. ∎
Status of the hypothesis: proved only at `δ ≤` Johnson (BCHKS25 / in-tree ladders); the
`d = 1` hidden-derivative ledger (`δ ≈ 0.3090`, rate 1/2, `|F| ≈ 2^250`) is computational
evidence under a parametrically-read Lean development, not a theorem of this repository.

**What is NOT provable today.**  No statement `|Λ(C^{≡m}, δ)| ≤ 2^{-128}|F|` for any `δ > δ_J`
at any prize rate, any `m ≥ 1`, any `|F| < 2^256`, by any complete argument in the literature
or in-tree.  Both grand challenges share the open window; for the list quantity the window is
`(1 − √ρ, 1 − ρ − H₂(·)/log₂|F|)`.

## 4. Smallest missing lemmas, per target

1. **Ceiling as a Lean theorem.**  The Elias-type input already exists in-tree:
   `AveragingListLowerBoundRS.averaging_list_lower_bound` gives, for any `g` with
   `g.coeff a ≠ 0` and any class map `cls : Finset ι → β`, a class of `≥ C(n, a)/|β|` subsets
   `S` whose nodal words `pS g v S = g − g_a·∏_{i∈S}(X − v_i)` are distinct and agree with `g` on
   `S`.  With `a = k + t`, `β = F^t`, `cls` = the coefficient vector in degrees `[k, a)`, and
   the common degree-`[k, a)` part subtracted, this is exactly `|Λ(RS_k, 1 − a/n)| ≥ C(n, a)/q^t`
   (the §2.2 Elias crossing `δ_E`).  Missing: the ~40-line bridge from that statement to
   `ListDecodable.Lambda (rsCode dom k)`, then `Lambda_le_Lambda_interleave` and a
   bignum-arithmetic instance at `(2^30, ρ, |F|)` (`C(2^30, a)` is a `2^30`-bit binomial —
   the instance needs a Lean-checkable lower bound on it, e.g. via `Nat.choose` monotonicity and
   a certified `2^{nH − o(n)}` estimate).  Estimated: one afternoon for the bridge; the numeric
   instance is the harder half.
2. **Conditional bridge as a Lean theorem.**  (a) CS25 Claim 3 = residual `hClaim3` of
   `rs_epsCA_implies_lambda_extended_cs25_of_residuals` (deep-hole word `1/(x−a)`, degree-lift
   `RS_k ⊂ RS_{k+1}`, Schwartz–Zippel collision count); (b) [GGR11] Lemma 2.10 at `r = 1`
   (`|Λ(C^{≡m}, δ)| ≤ (b+1)|Λ(C, δ)|` for `δ ≤ 2δ_min/3`) — a greedy row-selection argument,
   not in-tree; the in-tree upper sandwich `Lambda_interleave_le_pow` gives only `|Λ(C)|^m`.
3. **Unconditional beyond-Johnson (route iii).**  A root-count lemma for hidden-derivative
   interpolants, `#{P ∈ F[X]_{<k} : Q(X, P, P^{[1]}, …, P^{[d]}) = 0} ≤ poly(n)`, replacing
   [Kop15]'s `q^{4d+6}`.  Not claimed anywhere; for `d = 0` it is `deg_Y Q` (GS).  If true at
   `d = 1`, the `d = 1` LD-setting threshold `δ = 0.3101` (rate 1/2, exact continuum limit, HD1
   note §3) would become a Challenge-2 result for the base code, and with `r = 1` (since
   `0.3101 ≤ 1/3`) for every `m` at factor `≤ 4`.
4. **Any route to `1 − ρ`.**  Same as Challenge 1: derandomize Thm 4.15 for smooth `L`
   (ABF26 §7), or the CORE.

## 5. The Lean file (`ArkLib/Research/ProximityGap/Frontier/_FBGrandLDBox.lean`)

Imports only built ArkLib substrate (`JohnsonListBound`, `ListDecodability`,
`JohnsonSplitSupply`, `InterleavedCode`); elaborates lock-free in ~15 s via
`fable-lean.sh`; `#print axioms` on all 11 theorems: `[propext, Classical.choice, Quot.sound]`
(`interleave_eq_interleavedCodeSet`: `[propext, Quot.sound]`).

* `interleave C κ` — ABF26 Def. 2.9 on `ι → (κ → F)`; `= Code.interleavedCodeSet` (rfl).
* `mem_relHammingBall_iff`, `agree_ge_of_mem_closeCodewordsRel` — distance/agreement bridge
  absorbing the classical-decidability instance of `relHammingBall` once.
* `exists_row_ne_of_ne`, `interleave_list_card_le` — row-to-column agreement + Johnson.
* `Lambda_interleave_le` — **`|Λ(C^{≡κ}, δ)| ≤ n²/(a² − nb)`** for any code with pairwise
  agreement `≤ b`, `nb < a²`, `δn + a ≤ n`, every finite `κ`.
* `Lambda_le_Lambda_interleave` (`κ` nonempty), `Lambda_interleave_le_pow` — the sandwich.
* `Lambda_rs_interleave_le` — RS instantiation, `b = k − 1`, any injective domain.
* `prize_rate_half/quarter/eighth/sixteenth` (`n = 2^30`), `koala_rate_half` (`n = 2^18`),
  `prize_rate_half_budget` (`2^128·|Λ| ≤ |F|` for `|F| ≥ 2^158`).

Not in the file, deliberately: any statement about `δ > δ_J`; any smoothness hypothesis
(unused); Lemma 2.10; Elias.

## 6. Reproduction

    # numbers of §2 (exact isqrt for a_J/cap; float scans for Elias; exact binomials for KKH)
    nice -n 10 python3 <scratchpad>/ld_numbers.py ; nice -n 10 python3 <scratchpad>/ld_numbers2.py
    # (inline scripts reproduced in the lane transcript; formulas stated in §2.2)
    # Lean, lock-free, no lake build:
    fable-lean.sh <PRIV> <worktree> ArkLib/Research/ProximityGap/Frontier/_FBGrandLDBox.lean

## 7. References

* [ABF26] Arnon, Boneh, Fenzi, *Open Problems in List Decoding and Correlated Agreement*,
  ePrint 2026/680 rev. 3 (2026-07-06): Defs 2.8, 2.9, 2.11–2.13, 3.1, 4.3; Lemmas 2.10, 3.7,
  4.16, 6.8; Thms 3.2, 3.9, 4.7, 5.1–5.4; Cors 3.3, 3.8, C.6, C.7; §6.4 Tables 2–5; §7.
* [GGR11] Gopalan, Guruswami, Raghavendra, list decoding of interleaved codes (as cited by ABF26
  Lemma 2.10).  [Joh62], [Eli57], [ST20], [KKH26], [Jo26] (ePrint 2026/891), [GCXK25]
  (ePrint 2025/870), [BCHKS25], [CS25], [Kop15] Thm 4.3, ECCC TR26-164 rev. 1 Thm 2.1 —
  all as cited in ABF26 / the campaign ledger.
* Campaign: `deltastar-hdd-cap-design-2026-09-06.md` §4/§4.5 (Kopparty list, √-wall),
  `deltastar-hd1-hidden-derivative-interpolation-2026-09-05.md` §0/§5,
  `deltastar-sw1-lit-2026-09-05.md` §0/§3.2/§3.4, `deltastar-abf26-ld-mca-bridge-2026-06-13.md`,
  `deltastar-464-attack-10-ld-to-mca-collapse-alternate-reduction.md`,
  `Frontier/_Attack10LDtoMCAJohnsonCeiling.lean` (`johnsonLiftRadius_gt_johnson_iff`),
  `ArkLib/.../Connections/ListDecodingAndCA.lean` (T5.1–T5.4 in-tree shapes),
  `ArkLib/.../ProximityGap/JohnsonListBound.lean`, `RSLambdaSubJohnsonMCA.lean`,
  `AllRatesJohnsonInstances.lean` (GS caps at `n = 2^20`), `EpsMCAInterleavedList.lean`.
