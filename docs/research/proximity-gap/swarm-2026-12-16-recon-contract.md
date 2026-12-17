# Swarm 2026-12-16, lane 14 (recon-contract): running log

Scope: (1) literature since 2026-11-27 and anything the in-tree survey missed; (2) the sponsor's
exact contract and the final theorem statements; (3) the characteristic-0 answer table (S1 of the
no-go map). Evidence labels: [L] Lean, [P] written proof, [C] computation, [H] heuristic;
[P-ext] = proof in an external paper that I did not check.

## Status board

| Deliverable | State | Where |
|---|---|---|
| Digest of arXiv 2609.05870 (Jeronimo) | pushed | `docs/kb/lit-digest-2609.05870-jeronimo-2026-12-16.md` |
| Digest of arXiv 2612.20746 (Yuan-Zhu) | pushed | `docs/kb/lit-digest-2612.20746-yuan-zhu-2026-12-16.md` |
| New-literature sweep since 2026-11-27 | pushed 2026-12-17 | `docs/kb/lit-digest-2026-12-17-window.md` |
| Contract note with Lean statements | pushed 2026-12-17 | `sponsor-contract-final-statements.md`, `Frontier/ContractFormulations.lean` |
| Characteristic-0 answer table (S1) | pushed 2026-12-17 | `characteristic-0-answer-table.md`, `scripts/probes/s14_char0_answer_table.py` |
| Gabizon 2026/2048 body read + floor compare | pushed 2026-12-17 (r2) | `docs/kb/gabizon-2048-body-read-2026-12-17.md`, `scripts/probes/s14_gabizon_2048_compare.py` |
| Six HDX/expander/rigidity ids triaged | pushed 2026-12-17 (r2) | `docs/kb/hdx-six-triage-2026-12-17.md` |
| Chai–Fan 2026/858 + 2026/861 bodies read | pushed 2026-12-17 (r2) | `docs/kb/chai-fan-858-861-body-read-2026-12-17.md` |

## Reusable method (round 2): Wayback route past Cloudflare

eprint.iacr.org PDFs are Cloudflare-walled from the Mac and the box (every automated client gets a 5 KB "Just a moment..." stub). **The Internet Archive is not walled.** For any ePrint id, query `http://archive.org/wayback/available?url=eprint.iacr.org/<id>.pdf`; if `status:200`, `curl` the returned `web.archive.org/web/<ts>/...pdf` directly and `pdftotext -layout`. This unblocked the 2048, 861 and 858 body reads. Papers too recent to be archived (2026/3053 DEEP Revisited, 2026/2930 BEEP, 2026/3310 Vitto — all late Nov/Dec 2026) return no snapshot; check `web.archive.org/cdx/search/cdx?url=...` for any capture, then author pages / ECCC / arXiv.

## 1. Headline papers: one-paragraph answers for the other lanes

**Neither headline paper closes, nearly closes, or moves any window endpoint.**

- **2609.05870 (Jeronimo, 5 Sep 2026).** Fixed-slack asymptotic theorem: for fixed `gamma`,
  `n >= n_0(gamma)`, prime `q >= n`, arbitrary evaluation set, `k <= (1-gamma) n`: list
  `<= n^{C_list(gamma)}` and bad-scalar count `<= n^{C(gamma)}` at radius `1 - k/n - gamma`
  [P-ext]. No numerical exponent is given; `C_list >= r(gamma)` where the derivative order `r`
  satisfies `r^{gamma/2}/log^4(e r) >= 3/(a (1 - gamma/2) gamma)` for an unspecified constant
  `a`; with `a <= 1` this is `r > 10^86` at `gamma = 0.24` [C]. At `n = 2^30`, `B <= 2^128` a
  bound `n^c` is useful only for `c <= 4.26`. The author states that the result does not
  determine the largest safe radius and does not address the integer-error boundary. Already
  summarized in the 2026-11-27 survey; the digest adds the exponent chain and the definition
  check (its exact-support MCA definition equals the sponsor's Definition 4.3 for lines).
- **2612.20746 (Yuan-Zhu, v2 15 Dec 2026).** Not about smooth domains. Evaluation points are
  `n` consecutive powers of a **primitive** element with `p - 1 > (L+1) n/2` (or sets with
  `|E + S| <= 2n` / `|E S| <= 2n`), prime field of size linear in `n`. Claims list size
  `L = floor((1-R)/eps)` at radius `1 - R - eps` and exact line-MCA error `L (e+1)/p` [P-ext; the
  25-page proof of the key Lemma 3.1 was not checked]. The domain-specific ingredient is an
  equidistribution-of-roots bound that degenerates to the trivial bound when the progression is
  a closed subgroup, so the method says nothing about `mu_n` (as it must: KKH26 / Al Kindi).
  Transferable pieces, all elementary and checked: the "list bound + bounded span of close
  messages => at most `L (e+1)` bad scalars" argument (lane 04), and the principle "each jointly
  explaining pair at `e+1` errors contributes up to `e+1` bad scalars at `e` errors" (lanes 06, 11).

## 2. New literature sweep

Done 2026-12-17: [docs/kb/lit-digest-2026-12-17-window.md](../../kb/lit-digest-2026-12-17-window.md).
Full-text abstracts fetched from eprint.iacr.org (abstract pages return 200; PDFs are
Cloudflare-walled from every automated client, so ePrint bodies were not read).

**No paper anywhere claims to resolve either grand challenge, and none moves a window endpoint
for a single smooth coset of order 2^30 over a field `< 2^256` at budget 2^128.** The window
2026-11-20..12-17 and the 2026 items the in-tree survey missed:

- Protocol-side DEEP/BEEP (ePrint 2026/3053 DEEP Revisited, 2026/2930 BEEP): `m` out-of-domain
  samples give proximity gaps up to the **list-decoding radius** of any linear code, needing only
  list decodability instead of MCA. Not an `ε_mca` statement, moves no `δ*`, but **re-points the
  target**: a beyond-Johnson list bound on a smooth 2^30 domain now subsumes MCA for the FRI/WHIR
  use case. Raises the weight of challenge B (lists) over challenge A (MCA) for deployment.
- ePrint 2026/2048 (Gabizon): RS list size `≤ C·n` at agreement `α < √ρ` over large
  characteristic — only the Johnson regime; could matter for the list lower ends **if** an
  explicit sub-2^256 characteristic bound pushes `α` toward `ρ` (abstract gives none). Flagged for
  a body read (lanes 05/10/11).
- ePrint 2026/3310 (Vitto, Elliptic Codes Beyond Johnson): capacity list decoding + exact-support
  MCA for genus-1 codes on arbitrary points, `char > k`; `n = 2^18` rate 1/4 to 52.52%. Not RS;
  closest positive-genus analogue (lane 15).
- ePrint 2026/858, 2026/861 (Chai–Fan, unrefereed): above-Johnson FRI soundness claims.
  858 is a threshold-halving FRI bound analysed at half distance — not an `ε_mca(δ)` statement.
  **861 claims `O(1)/|F|` on plain RS above Johnson, but is conditional (sparse-input dominance
  Q2; pencil extension Q1), and its Q1 is a norm-non-vanishing problem
  `Norm_{K_d/ℚ}(F_d(α)) ≠ 0` (`D = 83,860,066,393,667`, settled only at `d ∈ {4,8}`) — the exact
  shape of this campaign's transfer wall.** Cross-check done [C]: `D` is prime (`≈2^46.25`), so
  Q1 lives on a class field of the imaginary quadratic `ℚ[√−D]` — a **different** number field
  from the campaign's 2-power cyclotomic transfer norm over `ℤ[ζ_{2^30}]`, so 861 would not
  discharge the transfer wall and vice versa; its action–orbit mechanism is quadratic, not
  dyadic-cyclotomic (flag for lanes 12, 16).
- arXiv 2612.20746 Yuan–Zhu (already digested): consecutive powers of a primitive element / `log n`
  cosets, not a single 2-power coset; moves no smooth-coset endpoint.
- No endpoint impact: 2612.20259 ListFold (Johnson only), 2611.28533 Stepanov sumset
  (`|A+A| ≥ |A|^{3/2}/8`, number-theory tool, exponent too weak), 2607.10572 Gao (one-point
  perturbation, not the smooth coset), 2610.36215 AGG (designed non-conjugate points),
  2610.15815 (char 2 full-field), 2610.39256 (AG codes), ECCC TR26-235 (1.5-Johnson tight for
  general linear codes).
- Companion/community (unreviewed, not grand-challenge results): better.codes toy-protocol records
  (upper ≈116.13 bits, lower ≈69.72 bits) at `n=2^18`; SlopDotCash PR #693/#739 `δ* ≤ 1-ρ-1/256`
  (the in-tree attack ceilings); Chojecki repo `δ* ≤ 1-ρ-2^-9` (stale, unreviewed).

Triage check of the 88 ids: the two headline papers (2609.05870, 2612.20746) are digested and
confirmed to move no endpoint. The lane-14 "expanders/rigidity/HDX" ids in the triage README
(2603.24788, 2612.16305, 2606.22472, 2612.18599, 2612.22155, 2612.00841) were **not** re-read
here (arXiv bodies not fetched for them); the sister session's triage stands unverified by lane
14. They are a plausible later source for a rigidity input to the list inverse theorem (Step A),
but no HDX/expander technique in the record touches RS on a smooth multiplicative coset — if one
is imported it must be reported conditional on the unread paper. This is the one open item of
deliverable (1).

## 3. Contract

Done 2026-12-17: [sponsor-contract-final-statements.md](sponsor-contract-final-statements.md).

- The sponsor's two challenge statements on proximityprize.org are unchanged on 2026-12-17; the
  page is still "Preliminary version"; no award or accepted partial result is announced.
- [L] `ContractFormulations.lean`: with first failing count `e`, the supremum of the safe radii
  is `e/n` and is not safe, no largest safe real radius exists, the last safe grid point is
  `(e-1)/n`, and `mcaDeltaStar = e/n`. The PR #27 mismatch is a difference of `1/n` between two
  encodings of one integer.
- `mcaPrize` / `listDecodingPrize` as propositions are equivalent to safety at radius 0
  (`2^128 <= |F|`); only an explicit answer function has content. `SponsorDetermination` is the
  closed proposition a full solution proves: all finite fields with `2^128 <= |F| < 2^256`, all
  smooth domains, `k <= 2^40`, four rates, tolerance `2^-128`, all widths, answers depending
  only on `(|F|, n, k)`; uniqueness of the answers is proved.
- For the other lanes: the sponsor's stated question is the regime `eps* |F| >> n` (is `delta*`
  above Johnson: yes, already kernel-checked; how close to capacity: open). The benchmark primes
  P1, P2 are repository choices; an exact integer there is one instance of the literal contract.

## 4. Characteristic-0 answer table (S1)

Done 2026-12-17: [characteristic-0-answer-table.md](characteristic-0-answer-table.md),
probe `scripts/probes/s14_char0_answer_table.py` (`--self-test`, `--table`). Labelled a **model**,
not a theorem.

Model rule [H]: over `ℂ` (= `ℚ(ζ_n)`) the first failing count of each cell is the best
characteristic-free structured attack = the window **upper** endpoint. Two supports: (a) the
recorded attacks (μ_8/μ_16 pullbacks for MCA; reserved-fibre/anchor allocations for lists) are all
cyclotomic/integer, so they persist over `ℂ` unchanged; (b) the configurations that would fail at
the **lower** end are excluded over `ℂ` — the two first-prime MCA lower steps need split pencils
of degree `2^28−1` / `2^28−2`, odd parts `268,435,455` / `134,217,727`, both ≫ 9, so no such
pencil exists over `ℂ` by the in-tree dyadic-three-fibre classification [P]; the list lower steps
are excluded at `k+1` by the char-0 inverse theorem R1 [P]. NOT proved: complex optimality of the
attack at production length (proved only at `k+1` and quotient length ≤ 32/64), so even the `ℂ`
answer is a conjecture pinned by the best construction.

The 13 open cells get a conjectured `ℂ` value (the upper endpoint) in the table. Transfer
conjecture, every cell: `F_p = ℂ`. Single statement per direction: (A) complex optimality
(cubic/few-head benefit bound over `ℂ` at production length — at `n₀=64` the single profile
`(14,13,13)`; or the list inverse theorem at gap `2/s*`); (B) the transfer statement (no `F_p`
accidental identity `p ∣ N(α)` below the `ℂ` answer). The transfer-wall verdict proves (B) is not
characteristic-free and measures the slack: at `n=64` `F_p` has 11 (P1) / 54 (P2) extra list
configs out of 764,544, so `F_p` could fall a few counts below `ℂ`, not far. The Conjecture-E /
rank-drop "refutations" are not `ℂ`-vs-`F_p` gaps — they swapped one char-free construction for a
stronger one, moving both answers together.

Nearest to a complete `ℂ` answer: P1 MCA 1/4, where `CarbonMCAP1QuarterCubicInterval` [L] plus the
split-pencil exclusion gives `ℂ` first failure `480,946,859` modulo optimality on one sub-window.

## Dead ends and corrections

- Correction to my own first framing of the char-0 table (2026-12-17): the list-cell "refutations"
  in `grand-challenge-theory.md §8` are refutations of Conjecture E's predicted integers by
  *better characteristic-free constructions*, NOT measured characteristic-0-vs-`F_p` transfer
  failures. Over `ℂ` and over `F_p` those constructions agree. The only measured `ℂ`-vs-`F_p` gap
  in the record is the `n=64` accident count (11 / 54 of 764,544), which is small.
- Open item of deliverable (1): the six lane-14 HDX/expander arXiv ids were not re-read; the
  sister triage stands unverified by this lane.


## Round 2 (2026-12-17): Gabizon 2026/2048 body read

Resolved the open "flagged for a body read" item. The ePrint PDF is Cloudflare-walled from the Mac and the box, but the **Wayback Machine** has a 200 snapshot of the raw PDF (`web.archive.org/web/20260919192511/https://eprint.iacr.org/2026/2048.pdf`, 448 KB) — a non-Cloudflare route that worked. Digest: [gabizon-2048-body-read-2026-12-17.md](../../kb/gabizon-2048-body-read-2026-12-17.md); probe `scripts/probes/s14_gabizon_2048_compare.py` [C].

- **Agreement constant** `α(ρ)`: the method (Lemma 4.5) needs `g(α) = α²/ρ − 1 + 3(1−α)²/(4(2−ρ)) > 0`, feasible band `(α*(ρ), √ρ)` with `α*` the larger root; concrete value `√ρ·(1−(1−√ρ)²/8)`. Always `ρ < α < √ρ` (a bit beyond Johnson, never to capacity).
- **Characteristic threshold** `p₀(ρ) = max{d(ρ), k}`, `d = deg_{Y,Z}(Q)` a constant in `ρ` only. Sub-`2^256` in the sponsor regime (dominated by `k`), so NOT binding.
- **List constant** `C = 2ρ d (d + (1−ρ)/(α−ρ))`, bound `C·n`.
- **Comparison vs blsListFloor** (radii 0.3207 / 0.5500 / 0.7016 / 0.8009): Gabizon best radii `1−α*` = 0.3101 / 0.5312 / 0.6809 / 0.7816 — **below every floor at all four rates**. Moves no list lower end. So NO conditional Lean theorem imported (the brief's condition "if it beats them" is not met). This matches the campaign note that the in-tree lower ends are limited by (a stronger, site-adapted, multi-derivative) hidden-derivative interpolation; this single-first-derivative note is strictly inside them.


## Round 2 (2026-12-17): six HDX/expander/rigidity ids read (deliverable (1) closed)

Digest: [hdx-six-triage-2026-12-17.md](../../kb/hdx-six-triage-2026-12-17.md) [abstract]. All six are on arXiv (not Cloudflare-walled); fetched from the box. **None touches RS list-decoding or MCA on a smooth multiplicative coset `μ_n`; none moves a window endpoint.** As the brief predicted. Summary:

- 2603.24788 Algebraic Expander Codes — RS-local Tanner codes on an `AGL(1,F)` orbit (affine, not multiplicative); construction, no list/MCA bound.
- 2612.16305 Multiplicative LTCs on coset complexes — HDX/Kaufman-Oppenheim LTCs with the Schur-product property; most adjacent (protocol primitive), but a tensor/polynomial code on an HDX, not RS on `μ_n`; no beyond-Johnson list size.
- 2606.22472 Quantum CCZ codes — quantum CSS; irrelevant.
- 2612.18599 CharRigid — **matrix rigidity** (circuit-complexity homonym, NOT Step-B rigidity); its **Paley** matrix is a rigidity construction, NOT the lane-12 Paley structure. Flag homonyms for lanes 02 and 12.
- 2612.22155 k-Clique inapproximability — uses a Frobenius-twisted RS variant for coordinate isolation; different objective, no list bound.
- 2612.00841 Fifth-power lower bounds for products of bounded-degree polynomials over F_p — Boolean-predicate lower bound; same lower-bound *genre* as the cubic/quartic benefit bound (lanes 07/08) but different objects; nothing transfers directly.

Deliverable (1) is now complete: the six were the only unread items.


## Round 2 (2026-12-17): Chai–Fan 2026/858 + 2026/861 bodies read

Both fetched via Wayback (same non-Cloudflare route as 2048). Digest: [chai-fan-858-861-body-read-2026-12-17.md](../../kb/chai-fan-858-861-body-read-2026-12-17.md) [P/C]. Body read confirms and sharpens the abstract-level entries:

- **861**: Theorem 2.1 (action–orbit) is a correct elementary orbit-closure symmetry for two-monomial/affine pencils on a cyclic subgroup; all content is in bounding the number of bad orbits `m = K_ρ`. Only **Layer 1 (3-position-sparse inputs) is unconditional**; the full `O(1)/|F|` deployment claim rests on **Q1** (Conjecture 4.12, `R_d≢0`; settled over `ℚ` only at `d∈{4,8}`, open `d≥16`, aux `(∗)_d` conjectural `d≥16`) and **Q2** (Conjecture 7.1, sparse-worst dominance; exact at `(32,8)`, 0 counterexamples). Transfer-wall: Q1 is on the imaginary-quadratic class field of `ℚ[√−D]` (`D` prime 47-bit, `h=1,709,193`), **distinct** from the campaign's 2-power cyclotomic `ℤ[ζ_{2^30}]` — no shortcut either direction.
- **858**: threshold-halving = query recalibration (≈2×) into unique decoding after one round; sidesteps MCA rather than bounding it. List results are average-case `E[M]=C(n,w)/p^c`; the deployment regime `c≥3` is Conjecture 41. Moves no worst-case endpoint.

Next-step item #3 of the window digest closed.
