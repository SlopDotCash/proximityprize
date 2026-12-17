# The sponsor's contract: final theorem statements and the three readings of "largest delta*"

Date: 2026-12-17. Lane 14 (recon-contract) of the 2026-12-16 swarm. Evidence labels: [L] Lean,
kernel-checked and axiom-clean; [P] written proof; [S] the sponsor's own text; [H] my reading.

This note answers the first open item of issue #164: the exact sponsor-equivalent parameters and
quantifiers, and the mismatch between the attained-maximum formulation (`mcaPrize`) and the
supremum formulation (`mcaDeltaStar`) recorded by the audit merged as PR #27. It builds on
`surveys/2026-11-27-contract-and-literature.md` (Sections 2 and 4), which compared the Lean
definitions with the sponsor's definitions one by one and found them equal. What is new here is
(i) a kernel-checked proof that the three readings of the threshold are one number, in
`ArkLib/Research/ProximityGap/Frontier/ContractFormulations.lean`; (ii) one closed Lean
proposition, `SponsorDetermination`, that a complete solution has to prove, with each quantifier
traced to the sponsor's wording; (iii) a re-read of the sponsor's pages on 2026-12-17.

**Nothing in this note or in the Lean file determines a threshold.** Both challenges are open.

## 1. The sponsor's text on 2026-12-17

Fetched from `https://proximityprize.org/` and its terms page on 2026-12-17 and compared with
the transcription of 2026-11-27. The two challenge statements are unchanged, word for word:

> **The grand MCA challenge.** We are given a Reed–Solomon code `C := RS[F, L, k]` defined over
> some smooth evaluation domain `L ⊆ F`. The code has constant rate, and in particular the rate
> `ρ(C) := k/|L|` is one of `{1/2, 1/4, 1/8, 1/16}`. For a given `ε*`, say `ε* = 2^-128`,
> determine the largest `δ*_C ∈ [0,1]` such that `ε_mca(C, δ*_C) ≤ ε*`, assuming `|F|` is
> sufficiently large so that such a `δ*_C` exists.

> **The grand list decoding challenge.** We are given a Reed–Solomon code `C` as in the grand MCA
> challenge. For a given `ε*`, say `ε* = 2^-128`, and a constant `m`, determine the largest
> `δ*_C ∈ [0,1]` such that `|Λ(C^{≡m}, δ*_C)| ≤ ε* · |F|`, assuming `|F|` is sufficiently large
> so that such a `δ*_C` exists.

Other facts on the page [S]:

- The page is still headed "Preliminary version": "details may still change. We are actively
  seeking feedback from the research community before finalising the prize conditions."
- A submission is considered only after acceptance at a peer-reviewed conference or journal and
  must be public on ePrint or arXiv; the first public version is the timestamp. Formal
  verification is encouraged and not required. AI-aided work is allowed if human-verified.
- "We encourage submissions that make a significant contribution even if it is only partial
  progress." Awards may be split.
- Closing date: 23:59 UTC on 2027-12-31.
- Terms: the Ethereum Foundation, with the judges (Boneh, Fenzi, Arnon), has "sole and final
  discretion" over "whether and to what extent the submission resolves a challenge or constitutes
  significant partial progress". "Satisfaction of an apparent technical criterion does not create
  an entitlement to payment." The Foundation may revise the challenge, the companion paper and
  the criteria at any time.
- No award, no accepted partial result and no claim by another team is announced on the page.
- The page links a separate live companion challenge at better.codes (Lean-verified bounds on
  the soundness of the toy protocol of ABF26, Construction 6.9), with its own scoring.

The page does not define "determine" or "resolve". The companion paper (ePrint 2026/680,
April build, quoted in the 2026-11-27 survey, Section 4.3) adds the three sentences that fix the
quantifiers:

1. Resolving the challenge "requires specifying a `δ*_C` along with a proof that for all
   `δ > δ*_C` we have `ε_mca(C, δ) > ε*`" (and the same for lists).
2. "Ideally we could determine this `δ*_C` for every Reed–Solomon code ... However, we are mostly
   interested in determining `δ*_C` when `L` is a smooth domain, `k ≤ 2^40`, and `|F| < 2^256`."
3. "The challenge is to determine when is `δ*_C` greater than the Johnson radius. In particular,
   for which Reed–Solomon codes of interest is `δ*_C` close to the capacity radius of the code?"

## 2. Three readings of "the largest delta*", and the proof that they agree

Write `n = |L|`, `safe(δ)` for either `ε_mca(C, δ) ≤ ε*` or `|Λ(C^{≡m}, δ)| ≤ ε* |F|`. Both
error functions are monotone and depend on `δ ∈ [0,1]` only through `⌊δ n⌋` [L, upstream], so
the safe set in `[0,1]` is `[0, e/n)` for one integer `0 ≤ e ≤ n`, or all of `[0,1]`.

| Reading | In the tree | Value |
|---|---|---|
| First failing error count | `FullPrizeReview.correctBoundary n (some e) safe` | `e` |
| Supremum of the safe radii | `MCAThresholdLedger.mcaDeltaStar` | `e / n` |
| Attained maximum (the sponsor's literal words) | `GrandChallenges.mcaPrize` via `grandMcaChallenge` | grid point `(e-1)/n` |

Kernel-checked in `ContractFormulations.lean` [L], for an arbitrary predicate `safe` with
`correctBoundary n (some e) safe`:

- `sSup_safe_eq`: `sSup {δ | δ ≤ 1 ∧ safe δ} = e / n`.
- `not_safe_boundary`: `e / n` is not safe.
- `no_largest_safe`: there is no largest safe real radius in `[0,1]`. (For `e = 0` the safe set
  is empty; for `e > 0` it is a half-open interval.) So the sponsor's sentence, read over the
  reals, has no solution unless every radius is safe.
- `largest_safe_grid`: if `0 < e`, the grid point `(e-1)/n` is safe and every safe grid point
  `j/n` has `j ≤ e-1`. This is the datum `kStar = e - 1` of `GrandMcaResolution`.
- `sSup_safe_eq_one`: under `correctBoundary n none safe` the supremum is 1 and is attained.
- `mcaDeltaStar_eq_of_correctBoundary`: for a linear code `C` and tolerance `ε`, if the
  operational MCA contract has first failing count `e` then `mcaDeltaStar C ε = e / n`.
- `first_failure_pos_of_safe_zero`: if radius 0 is safe then `0 < e`.

**Resolution of the PR #27 mismatch.** The three formulations carry the same information: one
integer `e`. `mcaDeltaStar = e/n` (not attained), the last safe grid point is `(e-1)/n`
(attained), and they differ by exactly `1/n`. The only genuine defect is in `mcaPrize` and
`listDecodingPrize` **as propositions**: they assert that a crossing exists, which is classically
equivalent to safety at radius 0, hence to `2^128 ≤ |F|` for a proper Reed–Solomon code
(survey, Section 2.5). A proof of `mcaPrize D` therefore says nothing about the threshold. The
information is in the datum (`kStar`, or the `Boundary` value `some e`), and a statement that
claims to solve the challenge has to exhibit that datum as an explicit function of the
parameters. `SponsorDetermination` below is written so that this cannot be avoided.

**The clause "assuming `|F|` is sufficiently large so that such a `δ*` exists".** At radius 0 the
list size is 1 and `ε_mca(C, 0) = 1/|F|` for a proper linear code, so radius 0 is safe for both
challenges exactly when `2^128 ≤ |F|` (for `ε* = 2^-128`). Under the supremum reading this is the
whole content of the clause: `δ*` is positive iff `|F| ≥ 2^128`. Under the literal
attained-maximum reading the clause would require every radius to be safe, which never happens
for lists and needs `|F| > 2^128 · C(n, k+1)` for MCA; that reading is outside the range
`|F| < 2^256` the sponsor names, so it cannot be the intended one. Jo (ePrint 2026/1432, Theorem
5.2) uses the supremum reading in print.

## 3. The statement a complete solution must prove

```lean
/-- `ContractFormulations.SponsorDetermination` -/
def SponsorDetermination (mcaAns : (q n k : ℕ) → Boundary n)
    (listAns : (q n k m : ℕ) → Boundary n) : Prop :=
  ∀ (F ι : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (D : ι ↪ F) [ReedSolomon.Smooth D] (k : ℕ),
    2 ^ 128 ≤ Fintype.card F → Fintype.card F < 2 ^ 256 → k ≤ 2 ^ 40 →
    hasPrizeRate (Fintype.card ι) k →
    correctBoundary (Fintype.card ι) (mcaAns (Fintype.card F) (Fintype.card ι) k) (fun δ =>
      mcaError (AffineLineGenerator F) (ReedSolomon.code D k) (δ : ℝ) ≤
        ((prizeThreshold : ℝ≥0) : ENNReal)) ∧
    ∀ m : ℕ, 0 < m →
      correctBoundary (Fintype.card ι) (listAns (Fintype.card F) (Fintype.card ι) k m) (fun δ =>
        (Code.Lambda (interleavedCodeSet (κ := Fin m)
          (ReedSolomon.code D k : Set (ι → F))) (δ : ℝ) : ENNReal) ≤
          ((prizeThreshold : ℝ≥0) : ENNReal) * (Fintype.card F : ENNReal))
```

A complete solution in the sponsor's stated range is: two **explicit, evaluable** functions
`mcaAns`, `listAns` and a proof of `SponsorDetermination mcaAns listAns`. The MCA half and the
list half are the two grand challenges; either half alone is one challenge.

`SponsorDetermination.mca_unique` and `.list_unique` [L] show that two solutions agree at every
realised triple `(|F|, n, k)` (and width `m`), so the contract has exactly one answer there.
Existence of *some* pair of functions satisfying the proposition is a triviality of classical
logic (take the first failing count); the mathematical content is entirely in the closed form.
`RankReview.correctForEveryDomain` is of this trivial kind (its answer functions are a search
over support families) and must not be presented as a solution; see the 2026-11-27 survey,
Section 3.

Justification of each quantifier:

| Quantifier or constant | Sponsor's wording | Comment |
|---|---|---|
| `F` any finite field, `2^128 ≤ |F| < 2^256` | "`|F|` sufficiently large so that such a `δ*` exists"; "mostly interested in ... `|F| < 2^256`" | Lower limit: Section 2. Prime and extension fields are both included; the paper's own tables use a sextic extension of a 31-bit prime field. |
| `D` with `ReedSolomon.Smooth D` | "smooth evaluation domain"; ABF26 Def. 2.12: a multiplicative coset of a subgroup of 2-power order | Matches [survey, 4.7]. |
| `hasPrizeRate n k` | "the rate ... is one of `{1/2, 1/4, 1/8, 1/16}`" | Exact equality `2^j k = n`. |
| `k ≤ 2^40` | "mostly interested in ... `k ≤ 2^40`" | So `n ≤ 2^44`. No lower limit on `n` is stated. |
| `prizeThreshold = 2^-128` | "For a given `ε*`, say `ε* = 2^-128`" | The sponsor's "say" leaves other tolerances open; `correctForDomain` takes any `ε`. |
| affine line generator | ABF26 Def. 4.3: `f_1 + γ f_2`, uniform `γ ∈ F` | The paper considers lines only. |
| `∀ m > 0` | "a constant `m`" | Stronger than needed. In the cells studied so far the answer does not depend on `m` [L, per-cell]. |
| answer depends only on `(|F|, n, k)` | "determine ... `δ*_C`" | Forced: a finite field is determined by its order, the subgroup of order `n` is unique, and `x ↦ a x` carries `RS[F, aH, k]` to `RS[F, H, k]` preserving distances. So this is a property of the truth, not a restriction. |
| `correctBoundary` (safe iff `δ < e/n`) | "the largest `δ*`" together with "for all `δ > δ*` ... `> ε*`" | Section 2. |

For one instance (a fixed field, domain and rate) the corresponding statement is
`correctForDomain D prizeThreshold mcaAnswer listAnswer` with numerals for the answers, which is
what the exact benchmark cells already have (for example P1 MCA at rates 1/8 and 1/16).

## 4. What the sponsor would accept [H]

This section is my reading of the text in Section 1; the terms give the judges full discretion,
so none of it is a guarantee.

1. **Literal resolution.** The exact first failing count for every code in the range of
   Section 3, with a proof of failure above it. An exact integer is what "determine the largest
   `δ*`" plus sentence 1 asks for. No tolerance or error term is mentioned.
2. **What the sponsor says it wants to know.** Sentence 3 and the paper's Table 1 concern the
   regime `ε* |F| ≫ n`: is `δ*` above the Johnson radius, and how close to capacity is it. The
   first question now has a kernel-checked answer, yes at all four rates for primes
   `P_BLS ≤ p < 2^256` at `n = 2^30` (`SponsorRegimeBracketV3/V4`). The second is the open one.
   A theorem giving `1 - ρ - δ* = Θ(H(ρ)/log_2(ε*|F|))` with matching constants for smooth
   domains over prime fields, or matching upper and lower bounds on `e*` up to `o(n)`, would
   answer the paper's question even without the exact integer; whether it would be judged a
   resolution or "significant partial progress" is for the judges.
3. **Fields and domains.** All finite fields of the stated size are in scope, but the paper
   calls prime fields over smooth domains "our main point of interest" (remark after its
   Theorem 4.18/4.19), and the published counterexamples to up-to-capacity behaviour live in
   small characteristic or at full length. A result restricted to prime fields is inside the
   stated interest.
4. **Process.** Peer-reviewed acceptance and a public preprint are threshold conditions. A Lean
   proof is not required and does not replace peer review.

**Consequence for the swarm's targets.** The benchmark primes `P1`, `P2` (budget `B = n` and
`2n` at `n = 2^30`) are repository choices. They satisfy the contract's hypotheses only in the
sense of `correctForDomain` for one field each; an exact answer there is an instance of
`SponsorDetermination` at one value of `q`, and belongs to the literal reading 1. The sponsor's
question 2 is decided in the cells of `SponsorRegimeBracketV3/V4` (`B` between about `2^118` and `2^128` at
`n = 2^30`), whose windows have relative width 0.13 to 0.19. Work that narrows those windows
addresses what the sponsor asks; work that pins a benchmark integer addresses the literal
statement at one field size. Both are partial results under the FAQ.

## 5. Checks

`scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ContractFormulations.lean` passes;
every `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound`.
