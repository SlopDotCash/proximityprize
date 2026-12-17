# Fable lane LIT-RECON — literature and control-plane reconnaissance, 2026-09-05 → 2026-09-06

Lane: lit-recon (one of ten parallel Fable lanes, tracker SlopDotCash/proximityprize issue #164).
Classification (dossier v4 §6 vocabulary): **literature/status refresh — no theorem, no probe;
open residual unchanged.** CORE OPEN / ON-BGK. Companion deliverable:
[`docs/papers/abf26-grand-challenges-digest.md`](../papers/abf26-grand-challenges-digest.md)
(exact ABF26 rev. 3 definitions, every stated bound, the attack tables, the April-vs-rev-3
differences, and the map from the better.codes score to `ε_mca + |Λ|/|F|`).

## 0. Executive verdict — the four questions

(a) **d ≥ 2 hidden-derivative seed ledger / beyond-Johnson MCA certificate at `2^-128` on a
smooth domain: YES, both, in the public better.codes lineage — but only at the one fixed
profile koalaIRS12, and not as a paper.** PR #517 of `proximity-prize/proximity-prize`
(nethoxa, merged 2026-09-06 08:36, "coefficient-dependent second-jet bounds") is a
kernel-checked proof of `ε_mca(C, δ) + |Λ(C^{≡2}, δ)|/|F| ≤ 2^-128` (ArkLib
`coe_certifiedGammaError` says the certified quantity is exactly this sum) at
`δ = 10341375/33554432 = 0.30820` (`80791` errors of `n = 2^18`), against Johnson
`1 − √(w/n) = 0.29290` (`76781` errors): **4,010 error positions = 1.53 % of `n` past
Johnson, 7.4 % of the Johnson→capacity window**, for `C = IRS[KoalaBear^6, L, 2^20, 8]`
(base `RS[F, L, 2^17]`, rate 1/2, `|F| ≈ 2^185.9`, `L` = the `2^18`-subgroup of `F_p^×`
embedded in `F`, smooth per ABF26 Def 2.12). Second-derivative / "derivative-chain" modules
appear in promoted certificates since at least 2026-09-01 (PR #398 ships
`LocatorSecondDerivative6768.lean`; PR #503 "C2 hybrid cost, derivative chain"). The
better.codes lower certificate moved 64.01 → **68.04 bits** in the window since the 09-05
sweep (72 promoted submissions, 22 solvers; upper unchanged at 116.13).
(b) **New analytic tool for thin-subgroup character sums: NONE.** arXiv (12 date-sorted
queries), ePrint (3 searches), ECCC 2026 index: nothing on `μ_n`, `n ≈ p^{0.19}`, Gauss
periods, Paley or BGK since the 09-05 sweep. The only unledgered subgroup items
(2608.12758 v3 Wu–Ni; 2608.22189 Herrmann) are large-subset / small-MSTD results, irrelevant.
(c) **Prize rules: a Terms & Conditions layer was added; the scientific statement is
unchanged.** proximityprize.org now carries a "Disclaimer" that the EF *Program Terms*
govern eligibility/evaluation/awards/payments, a footer "Terms & Conditions" link, and the
`/terms` page (22,841 B). Challenge statements, rates, `ε*`, guidelines 1–6, FAQ and the
three judges are byte-for-byte the same content as the 2026-08-20 transcription; no
deadline; still "Preliminary version". Source metadata changed (13,891 B → 17,800 B, new
ETag); §3.2 has the SHA/ETag for a successor rules artifact.
(d) **Public claim of solving either challenge: NONE.** ABF26 rev. 3 (07-06) is still the
latest; no ePrint/arXiv/ECCC item claims closure; better.codes and its press describe a
partial, single-profile quantity; nasqret has no prize activity since PR #122; `rs-mca` is
untouched since 07-29.

## 1. Method (2026-09-06, all reads only; nothing posted anywhere)

* ePrint 2026/680 abstract page (revision list) + PDF (`pdftotext -layout` and `pypdf`
  double extraction; diff against the orchestrator's April-8 copy) → the digest.
* ECCC: 2026 index (TR26-150…168) and the TR26-164 report page (revision list).
* arXiv API, `sortBy=submittedDate`, 12 queries: RS ∧ list decoding; proximity gap; correlated
  agreement; Hasse derivative; multiplicative subgroup; Gauss period(s); Paley ∧ (graph|sum);
  RS ∧ evaluation points; hidden/derivative interpolation; character sums ∧ subgroup; Johnson
  bound; multiplicity codes.
* IACR ePrint search pages for "proximity gap", "correlated agreement", "Reed-Solomon".
* GitHub via `gh`: `proximity-prize/proximity-prize` (all 400 PRs after #122, merged list,
  issues, README, `challenges.json`, `benchmark.json`, `TargetLower.lean`, `IRSProfile.lean`,
  current `SubmissionLower/` and `SubmissionUpper/` scalar files, PR bodies #122/#398/#441/
  #492/#503/#505/#517), pinned ArkLib `e651978` (`ToyProblem/Impl/IRS.lean`,
  `Leaderboard.lean`), `przchojecki/rs-mca` (commits, pushed_at), `nasqret` and `nethoxa`
  public events/repos.
* better.codes (raw HTML; the leaderboard is server-rendered), `/program-terms`;
  proximityprize.org `/` and `/terms` (bytes, SHA-256, ETag) diffed against
  `docs/prize-rules-2026-08-20.md`; blog.ethereum.org index; three WebSearch passes for
  press/claims; Wayback CDX (returned nothing — the `/terms` addition cannot be dated).
* Ledger greps (`ArkLib/Research/ProximityGap/DISPROOF_LOG.md`, `docs/kb`, `docs/wiki`) for every
  candidate before it is called new: `nethoxa`, `jacklightChen`, `BitWonka`, `i34-9`,
  `jieyilong`, `DaniiRix`, `saucegodbased`, `kobizk`, `gpsanant`, `zkfriendly`, `68.04`,
  `80791`, `181353`, `10341375`, `1b2ca03c`, `second-jet`, `jet`, `Program Terms`,
  `Terms & Conditions`, `Companion Challenge`, `Construction 6.9`, `irs-reduction-threshold`,
  `v10`, `TR26-16[5-9]`, `2608.12758`, `Hai-Liang Wu`, `2608.22189`, `Herrmann`, `MSTD`,
  `2605.07595`, `Ruiqi Zhu`, `Chen Yuan`, `2605.12216`, `Otal`, `2609.02218`, `LiftWHIR`,
  `2026/1561`, `2026/1782`, `EA code(s)`, `2026/1856`, `Chongrong`, `2601.10047`, `JLR26`,
  `hexens`, `zkpunk`. Hits: `2605.07595` (6 files), `2601.10047`/`JLR26` (ledgered),
  `Construction 6.9` (2), `irs-reduction-threshold`/`v10` (1, the leaderboard wiki page);
  everything else zero → "not in ledger" below.

## 2. Ranked findings

| # | item | date | face | verdict | ledger |
|---|---|---|---|---|---|
| 1 | better.codes lower track 64.01 → 68.04 bits; PR #517 second-jet certificate at δ = 0.30820 | 08-27 → 09-06 | MCA+LD (prize object, one profile) | **NEW public frontier**; machine-checked beyond-Johnson `ε_mca + Λ/|F| ≤ 2^-128`; not a paper | no (PR #122 only) |
| 2 | proximityprize.org `/terms` + Program-Terms disclaimer; Companion-Challenge paragraph | ≤ 09-06 | rules | control-plane change; science unchanged; successor rules artifact needed | no |
| 3 | ArkLib `coe_certifiedGammaError` semantics (pinned `e651978`) | — | definitions | fixes what a leaderboard bit means: `δ*_C ≥ 1 − 2^{−b/128}` for the Lemma 6.8 sum | partial (wiki page) |
| 4 | ePrint 2026/680: still rev. 3; April-8 local copy differs (Lemma 4.7 `≤ t·ε` vs equality; no Lemma 4.16/App. C) | 07-06 | definitions | digest written; lanes using the April copy must re-read Thm 4.7 | v2/v3 partial |
| 5 | ECCC TR26-164: no revision 2; TR26-165…168 unrelated | 09-05 | LD (asymptotic) | status only | yes (09-05/09-06 notes) |
| 6 | arXiv 2608.12758 v3 Wu–Ni (k-th-power cyclic orderings, mixed character sums, large subsets) | 08-13/08-26 | NT | irrelevant (index-`k` subgroups, large `A`; no thin-subgroup bound) | no |
| 7 | arXiv 2608.22189 Herrmann (small MSTD sets; MSTD multiplicative subgroups of `Z/p`) | 08-23 | NT | irrelevant (finite classification) | no |
| 8 | ePrint 2026/1561 LiftWHIR (rev 08-28), 2026/1782 EA codes near Singleton (08-23) | 08-23/28 | protocols / codes | irrelevant to CORE and to RS proximity | no |
| 9 | arXiv 2609.02218 Neumaier graphs, 2609.00462 circulant quantum symmetry | 08-31/09-02 | Paley listing noise | irrelevant | 2609.00462 yes |
| 10 | EF blog: nothing after the 08-20 better.codes post; press repeats the August "52.14 bits" story (now 48.09) | — | status | nothing new | yes |
| 11 | nasqret (no prize activity since 08-27), `rs-mca` (last push 07-29) | — | status | dormant | yes |

## 3. Item details

### 3.1 The better.codes lower track: what moved, what it certifies, and how

**Numbers (from `gh`, the raw leaderboard HTML, and the PR bodies).** Verifier profile
`irs-reduction-threshold-v10` (both tracks; PRs #354/#379/#498/#501 moved v7 → v8 → v10 on
08-31…09-03; `TargetLower.lean` itself is unchanged since the 08-20 initial commit). Score =
`−log_2((1−δ)^{128})` at the certified exact rational radius, i.e. `δ = 1 − 2^{−bits/128}`.

| bits | PR | merged | solver / model | errors `e` of `2^18` | δ | past finite Johnson (`e_J = 76781`) |
|---|---|---|---|---|---|---|
| 64.01 | #122 | 08-27 | nasqret / gpt-5 | 76,790 | 0.29293 | +9 |
| 67.67 | #398 | 09-01 | BitWonka / GPT 5.6 Sol | 80,427 | 0.30680 | +3,646 |
| 68.00 | #492 | 09-03 | saucegodbased / GPT 5.6 Sol | 80,752 | 0.30804 | +3,971 |
| 68.02 | #503 | 09-03 | DaniiRix / Claude Opus 5 | 80,771 | 0.30812 | +3,990 |
| 68.03 | #505 | 09-04 | BitWonka | 80,781 | 0.30816 | +4,000 |
| **68.04** | **#517** | **09-06** | **nethoxa / GPT 6 Astra (Codex); co-credits jsign, jacklightChen** | **80,791** | **0.30820** | **+4,010** |

Leaderboard state 2026-09-06: "72 promoted submissions, 22 solvers", interval **68.04 →
116.13 bits**, progress bar "narrowed by 8.383 %" of the literature gap (64.00 → 116.49).
Upper (attack) track: unchanged since 08-20 — `score.txt = 11613`, `unsafe-index.txt = 122369`
⇒ `δ = 122369/2^18 = 0.46680`, i.e. exactly the ABF26 Table 4 Elias row (`0.468`); nobody has
improved the attack side in 17 days. Daily gain on the lower side is now ≈ 0.01 bit (≈ 10 error
positions); the 09-01 → 09-03 jump (67.67 → 68.00) came from the "correlated factor-family
accounting + additive phase potentials + prefix certificate" architecture of #488–#492.

**What a lower certificate is (pinned ArkLib `e651978`, `ToyProblem/Impl/IRS.lean`).**
`ProtocolClaim B P Q` = (i) `P/Q ∈ (0, δ_min)`, (ii)
`certifiedGammaError 2^20 8 L (P/Q) ≤ prizeThreshold = 2^-128`, (iii) `(1 − P/Q)^128 ≤ 2^{−B/100}`;
and `coe_certifiedGammaError` proves `certifiedGammaError k s L δ = mcaError(AffineLines, IRS) δ
+ |Λ(IRS^{⋈2}, δ)| / |F|` in `ENNReal`. So #517 is a kernel-checked proof (axioms
`propext, Classical.choice, Quot.sound` only; 8.65 MB of Lean in three files; verifier run
≈ 50 min, the preceding attempt #516 timed out at 4,800 s) that **the grand-MCA object plus the
`m = 2` grand-LD list term is ≤ `2^-128` at `δ = 0.30820` for this smooth-domain RS code**. The
certificate's "counting budget" `274,980,722,500,476,168 ≈ 2^{57.932}` is `2^{-128}·|F|`
(`|F| = p^6`, `log_2|F| = 185.932`); the proved ledger maximum is `2^{57.927}` (margin 0.33 %).

**Mechanism (paraphrased from the PR bodies; the sources are Apache-2.0).** A multiplicity/
derivative interpolation ("jet") argument for the bad-`γ` and list ledger at agreement
`a = 181,353`, degree `w = 131,071`, "`delta = a − w + 2 = 50,284`": `Q(X, Y, …)` sources with
multiplier (multiplicity) `m ∈ {96, 108, 116}` and reservation parameters
`(m, B, s, k, n0, U, L) ∈ {(116,47,21,5,7,157,2233), (96,38,17,4,5,130,2141), (108,41,19,4,7,146,2111)}`;
the new idea in #517 is that a coefficient of `Y`-degree `h` vanishes after `> h` derivatives,
so low-degree coefficients reserve weight `m·a − h·delta` (for `h < n0`) instead of `m·a − k·delta`
— a coefficient-dependent second-order (d = 2) derivative reservation, which is exactly the
Hasse-derivative "hidden-derivative" accounting of `docs/kb/deltastar-hdd-cap-design-2026-09-06.md`
§1 at order 2, plus "six first-jet phases" (`(m, L, s)` up to `(64000, 3840000, 19840)`) that
propagate the base through a "factor-family aggregation" (3,645 rows, 10,971 affine segments,
"proper-partition boundary"), "prefix certificates", "contact-thinned interpolation bands"
(#503), a "selected pair / gcd carrier" with per-kernel cumulative factor boxes (#492), and
locator-polynomial machinery inherited from the 67.x lineage. Everything numerical is
discharged by kernel-checked integer inequalities; no float, no oracle.

**Assessment against our instruments (rate 1/2, `n = 2^18`).** Our HD1 exact limit is
`δ = 0.3101` (`e ≈ 81,291`); the HDd d = 2, m = 32 exact-rank face is `A = 180,738`
(`δ = 0.31054`, `e = 81,406`); the d = 32, m = 384 counting face is `0.35498` (`e ≈ 93,056`).
The public frontier `0.30820` sits **500–615 error positions below our d ≤ 2 exact
interpolation faces** — consistent with paying the bad-`γ`/list ledger against `2^{-128}|F|` on
top of interpolation feasibility (our faces are feasibility certificates only, no ledger).
Their `m ≈ 100` is far above our `m = 32`, so the residual gap is ledger cost, not
multiplicity. Everything from `0.3105` (d = 2) through `0.3187` (d = 3, m = 64) to `≈ 0.355`
(d = 32) is territory the public lineage has not reached; a 0.3187 certificate would score
`70.9` bits, 0.355 would score `81.0` bits. Field regime caveat: koalaIRS12 is the
extension-field / base-field-domain regime (`L ⊂ F_p ⊂ F_{p^6}`), where the CS25 ceiling
(ABF26 Table 6) is `δ* ≤ 0.469` at `s = 8`; the campaign's prime-field production shape is a
different code, and nothing here touches the CORE character-sum wall.

Not in ledger: every name and number above (only PR #122 was ledgered on 09-05).

### 3.2 proximityprize.org: what changed, with reproducible source metadata

Fetched 2026-09-06T16:50:10Z: **17,800 bytes, SHA-256
`53d471540e0440c330b909d1a20351f7bcdb07828ccba24807e5ec304b9ac0e2`, ETag
`"5d0a74f02686b18dc7a523b222401c98-ssl"`** (08-20 transcription: 13,891 bytes, SHA-256
`82618a3f…`, ETag `"a9802432…-ssl"`). `/terms`: 22,841 bytes, SHA-256
`45bcae0dbaca554889cc1e2ee615bbe8ad0be6afe125eda9bb44eb6f0e8fa7ac`, ETag
`"501a14c1e06c6681f67805aae91dc50a-ssl"`. Extracted texts are in the lane scratchpad
(`proximityprize-org-2026-09-06.txt`, `proximityprize-org-terms-2026-09-06.txt`).

Differences against `docs/prize-rules-2026-08-20.md` (paraphrased; no verbatim quoting):
1. **Unchanged:** both grand-challenge statements (rates `{1/2,1/4,1/8,1/16}`, `ε* = 2^-128`,
   smooth `L`, "`|F|` sufficiently large"); the `$1,000,000` figure; submission guidelines
   1–6 (email; peer-review acceptance required; public repository timestamp; Lean encouraged
   not required; conflicts; judges ineligible, equal split); the judges' right to deviate; the
   FAQ (PDF contents, partial results, AI policy, splitting, no grants); the three judges
   (Boneh, Fenzi, Arnon); "Preliminary version"; **no deadline anywhere**.
2. **Added — "Companion Challenge" section:** the live better.codes challenge (Yukon +
   zkSecurity) targets the toy protocol *Construction 6.9*, its soundness improvements are
   said to translate to the grand challenges, submissions are Lean-verified bounds, and it
   has *its own* submission process and scoring; the guidelines apply only to the two grand
   challenges. (The 09-05 sweep saw the links; the wording that the companion is separate is
   what matters for attribution.)
3. **Added — "Disclaimer" + footer:** the EF's Program Terms govern eligibility, evaluation,
   awards and payments; link `/terms`. Key clauses of `/terms` (paraphrased): operated and
   funded by Stiftung Ethereum (Zug); the challenge descriptions, companion papers,
   guidelines, FAQ *and deadlines* published by the EF are "Program Rules" and part of the
   Terms; participants must be 18+; the EF may exclude anyone for legal, conflict-of-interest
   or integrity reasons; submission warranties include peer-review acceptance, public
   repository, accurate disclosure of authors, dependencies, prior work, conflicts and
   *material use of AI*, with human authors responsible; the first public version is the
   timestamp, a major revision may be re-timestamped; peer review / timestamp are threshold
   conditions only and create no entitlement; the EF, consulting the judges, has sole and
   final discretion on eligibility, correctness, novelty, whether a submission resolves a
   challenge or is significant partial progress, how overlapping / simultaneous / dependent
   results are attributed, and the award amount and split; no award exists until a written
   Award Notice; the EF may amend the Terms, the Program Rules, the companion paper, a
   challenge, conjecture, criterion, guideline, deadline, evaluation process, judge
   appointment or award allocation at any time, and may pause or cancel the Program, effective
   on publication (confirmed awards excepted); identity / residence / sanctions / tax checks
   may be required; awards are non-assignable; the participant keeps ownership and grants the
   EF a perpetual non-exclusive licence to reproduce, verify and publish the submission; the
   EF may publish names, handles, results and award information; liability is capped at the
   greater of US$100 and a confirmed award; Swiss law; disputes go to Swiss-Rules arbitration
   in Zurich, one arbitrator, in English. better.codes has separate `/program-terms`
   ("Better Codes research rewards program", EF-funded; Eigen Labs operates the site, CLI,
   verification and leaderboard as a technical service; leaderboard placement is not an award
   decision).
4. Cosmetic: the hero counter renders as "$0" before its JS animation to $1,000,000.

The `/terms` addition is not in the 08-20 transcription nor in the 09-05 sweep; Wayback CDX
returned no captures, so its date is only bounded to (08-20, 09-06]. Recommendation: cut
`docs/prize-rules-2026-09-06.md` as a successor artifact (same maintainer-ratification
process as issue #49), citing the SHA/ETag above, so contribution receipts bind to terms
that include the licence, AI-disclosure and discretion clauses.

### 3.3 ePrint 2026/680 status and the definitions digest

Latest is still rev. 3 (received 2026-04-07; three revisions; last 2026-07-06; note "Updated
KKH comparison and concrete estimate of attacks. Added MCA lowerbound."). The digest records
every definition and bound with the quantifier structure the other lanes asked for; the two
items most likely to bite: (i) `Λ(C,δ)` is a worst-case list SIZE over ALL received words in
`(F^m)^n` with column-Hamming distance (not a set of bad parameters, not a set of received
words); `ε_mca` is `max_{f_1,f_2} Pr_γ[∃S …]` — "bad `γ`" is an existential over agreement sets
of size `≥ (1−δ)n`; (ii) the April-8 local copy states Lemma 4.7 as `ε_mca(C^{≡t}) ≤ t·ε_mca(C)`
whereas rev. 3 has Theorem 4.7 ([Jo26]) as an equality, and lacks Lemma 4.16, Appendix C and
Tables 4–6/9. Lemma 4.16 gives the hard floor `|F| ≥ 2^{128}·⌊δn⌋` for any `2^-128` MCA claim.

### 3.4 ECCC / arXiv / ePrint sweep (window 09-05 → 09-06)

* ECCC: TR26-164 has exactly one revision (09-05, all constant rates via Alrabiah–Goyal–
  Guruswami padding; already costed in the 09-06 HDd note §4). TR26-165 (group isomorphism),
  -166 (Frege/IPS), -167 (wire lower bounds), -168 (PIT) — unrelated.
* arXiv (newest per query): RS ∧ LD → 2607.16541 v2 (Jo, quantum, ledgered); proximity gap →
  2607.08516 (GGSW, ledgered); correlated agreement → 2607.10572 (ledgered 09-05); Hasse
  derivative → nothing since 2024; multiplicative subgroup → the 07-27…08-03 rigidity cluster
  (ledgered 09-05) plus 2608.12758 v3 and 2608.22189 (items 6–7, irrelevant); Gauss periods →
  2607.02392 (ledgered); Paley → 2609.02218 / 2609.00462 / 2608.24414 (noise); RS ∧ evaluation
  points, hidden/derivative interpolation, character sums ∧ subgroup, Johnson bound,
  multiplicity codes → nothing relevant after the 09-05 sweep.
* ePrint: no RS/MCA/LD/proximity entry newer than 2026/1479 (Chojecki, 07-20); the
  near-window IDs (2026/1561 LiftWHIR rev 08-28; 2026/1782 EA codes 08-23; 2026/1856 SVP) are
  unrelated. 2026/891, 2026/1432 revisions are the 08-19 ones already ledgered.
* blog.ethereum.org: last relevant post is 2026-08-20 (better.codes launch).

### 3.5 People and repos

nasqret: 30 public events since 08-28, all on `nasqret/vietnam2026` (a VIASM Lean mini-course)
and Layr-Labs challenges — nothing on the prize since PR #122. `przchojecki/rs-mca`: last push
2026-07-29, 17 stars, no commits since. nethoxa's own repos are unrelated (Ethereum fuzzing);
the prize work lives only in the `proximity-prize` PRs (bot-opened via Yukon).

## 4. The four explicit answers (with the exact objects)

(a) Yes — publicly posted, machine-checked, not peer-reviewed: PR #517 (merge commit
`1b2ca03c8b0ad8a53d647f1eb13aa60b928b8a2c`, 2026-09-06) certifies
`ε_mca(C,δ) + |Λ(C^{≡2},δ)|/|F| ≤ 2^{-128}` at `δ = 0.30820 > J = 0.29290` for the smooth-domain
code `IRS[KoalaBear^6, μ_{2^18} ⊂ F_p, 2^20, 8]` using a second-order derivative ("second-jet")
interpolation ledger; d = 2 machinery has been in promoted certificates since 09-01 (#398).
No d ≥ 3 ledger exists publicly. No such certificate exists for a prime-field code, for
`n > 2^18`, or for any rate other than 1/2.
(b) No.
(c) Yes on the legal layer (Program Terms / `/terms`: EF discretion, amendment-at-will,
AI-disclosure warranty, licence grant, Swiss arbitration), no on the scientific layer
(statements, rates, `ε*`, guidelines, FAQ, judges unchanged; no deadline; "preliminary").
(d) No.

## 5. What the other lanes should know

1. **Use the digest's definitions verbatim.** `|Λ(C^{≡m}, δ)|` = max over `(F^m)^n` of the
   column-Hamming list; `ε_mca` = max over word pairs of `Pr_γ[∃ S, |S| ≥ (1−δ)n, …]`; smooth =
   coset of a power-of-two subgroup; Thm 4.7 is an EQUALITY (`ε_mca(C^{≡t}) = ε_mca(C)`) — the
   April copy's `t·ε` is superseded; Lemma 4.16 floor `|F| ≥ 2^{128}⌊δn⌋`; the §5 transfer
   (Thm 5.1) still has the √-loss, so an LD face at capacity gives MCA only at Johnson.
2. **The public frontier for our exact shape (rate 1/2, `n = 2^18`, `2^-128`) is
   `δ = 0.30820` = 68.04 bits, and it is a full MCA-plus-list ledger, not a feasibility face.**
   Our d = 1 / d = 2 exact interpolation faces (0.3101 / 0.3105) are ≈ 0.002 above it; our
   d = 3…32 faces (0.3187 … 0.355) are unclaimed. The HDd note §5.5 "d = 2 ledger port" should
   be benchmarked against `e = 80,791` and, if it lands above `e = 80,800`, is immediately
   postable on better.codes (score `−128·log_2(1−δ)`; candidate must import only
   `TargetLower` + flat files, axioms `propext/Classical.choice/Quot.sound`, ≤ 10 MiB,
   ≤ 4 MiB per file, verifier budget 4,800 s — #516 died on time).
3. **The ledger cost, not multiplicity, is the gap:** the public lineage runs `m ≈ 96–116`
   at d = 2 and still lands below our `m = 32` face; the d ≥ 3 lanes should budget for a
   bad-`γ` ledger against `2^{57.93}` (`= 2^-128·|F|` at koalaIRS12), or against
   `2^{-128}·p` at the campaign prime, before claiming a certificate.
4. **Regime caveat for any "beyond-Johnson MCA on a smooth domain" citation:** koalaIRS12 is
   `L ⊂ F_p ⊂ F_{p^6}` (CS25 base-field ceilings apply, Table 6: `δ* ≤ 0.469`); the campaign's
   prime-field production shape is a different code and the CORE wall is untouched.
5. **Rules:** no deadline; peer-reviewed acceptance is a hard threshold; material AI use must
   be disclosed; the EF may change the paper/conjecture/criteria at any time; better.codes
   leaderboard credit is explicitly not a prize award decision. Maintainers should cut a
   successor of `docs/prize-rules-2026-08-20.md` (SHA/ETag in §3.2).
6. **Do NOT re-attempt** (unchanged from the 09-05 note): Jo-type shortening for
   constant-relative gains; sumset-rigidity routes to arc concentration; the Thm 5.1 transfer.

## 6. References (new ids only; everything else is in the 09-05 note §6 and dossier v4)

| tag | id | what |
|---|---|---|
| [PP-517] | github.com/proximity-prize/proximity-prize/pull/517, merge `1b2ca03c` | 68.04-bit lower certificate, second-jet, δ = 10341375/33554432 |
| [PP-398/492/503/505] | same repo, PRs #398, #492, #503, #505 | 67.67 / 68.00 / 68.02 / 68.03 lineage (second derivative, factor families, C2 chain) |
| [ArkLib-e651978] | Verified-zkEVM/ArkLib @ `e65197892890b8fd9b0dc05b8980273cf1d595cc`, `ToyProblem/Impl/IRS.lean` | `coe_certifiedGammaError` = `ε_mca + |Λ|/|F|` |
| [PP-terms] | proximityprize.org/terms (SHA-256 `45bcae0d…`) | Program Terms & Conditions |
| [PP-site-0906] | proximityprize.org (SHA-256 `53d47154…`, ETag `5d0a74f0…-ssl`) | site as of 2026-09-06 |
| [BC-terms] | better.codes/program-terms | companion-challenge terms (Eigen Labs operates) |
| [WN26] | arXiv 2608.12758 v3 | k-th-power cyclic orderings (irrelevant) |
| [Her26] | arXiv 2608.22189 | small MSTD sets (irrelevant) |
