# Literature digest: Proximity-Prize-relevant papers since 2026-11-27

Lane 14 (recon-contract), 2026-12-17. Companion to the in-tree survey
`surveys/2026-11-27-contract-and-literature.md`, which this extends. Evidence labels: [P-ext]
external proof not checked here; [C] my computation; [H] my reading. ePrint PDFs are behind a
Cloudflare challenge from every automated client; the abstract pages return 200, so statements
below marked **[abstract]** are the authors' own abstract wording (fetched 2026-12-17), not a
checked proof. arXiv bodies that were read are marked **[body read]**.

## 0. Headline

No paper found anywhere (ePrint, arXiv, ECCC, proximityprize.org, GitHub, talks) claims to
resolve either grand challenge, and **none moves a window endpoint for a single smooth coset of
order `2^30` over a prime (or `< 2^256`) field at budget `2^128`.** Every new positive result
needs one of: non-smooth / specially chosen evaluation points; "sufficiently large `n`" or large
characteristic with non-explicit constants; a modified protocol (out-of-domain samples, affine
combiners); or a non-RS code family. proximityprize.org is unchanged in substance (still
"preliminary version"; deadline 2027-12-31; peer-review required; no awards announced). The
ABF26 abstract page confirms the last revision is the "July 2026 Update: Updated KKH comparison
and concrete estimate of attacks. Added MCA lowerbound." — no revision after 2026-07-06 is
visible, consistent with the earlier survey. The July MCA lower bound is the information-set
bound `ε_mca ≥ ⌊δn⌋/|F|` already kernel-checked in-tree (`InformationSetLowerBound.lean`).

The two items worth another look if ePrint access is restored are the protocol-side DEEP/BEEP
reductions (they make the **list** quantity the operative one, which is this swarm's challenge B)
and the two unrefereed Chai–Fan above-Johnson FRI claims, one of which (2026/861) reduces to a
norm-non-vanishing problem of exactly the shape of this campaign's transfer wall.

## 1. Protocol-side: DEEP with several out-of-domain samples (makes list size the operative quantity)

### ePrint 2026/3053 — "DEEP Revisited" (Frolov, Thaler, Yogev, Zheng; revised 2026-11-27) [abstract]
With **multiple** out-of-domain (OOD) samples one gets proximity gaps up to the **list-decoding
radius of any linear code**. Two regimes: (i) general linear codes go from the 1.5-Johnson bound
to the full Johnson bound with a constant number of OOD samples, and with a constant agreement
loss achieve error `O(1/q)` for `q ≥ n` (adds 20–30 bits in hash-based SNARKs); (ii) for
Reed–Solomon the bounds apply **beyond Johnson even when the list size `L ≫ 2^λ`**, with
`O(log L / λ)` OOD samples for error `2^-λ`.

### ePrint 2026/2930 — "BEEP" (Bloemen, Garreta; v5 2026-11-27) [abstract]
Improved DEEP soundness for linear codes: `m` DEEP samples make the sampling error drop
exponentially in `m` (`m = 2…5` suffices in practice); the folding error is `(δn + 1)/|F|`.
Code-based IOPPs (WHIR, Ligerito, Basefold, …) then need only **list decodability**, not MCA,
with `δ` up to Johnson for arbitrary linear codes and "beyond Johnson for RS assuming the code is
`δ`-list-decodable, even without the `δ`-MCA property." An affine-folding variant gives folding
error `2/|F|`, below the affine-MCA error of CWYZ26.

**Which endpoint they move: none directly, but they re-point the target.** These are
protocol-modified statements, not `ε_mca` of the code as ABF26 Definition 4.3 defines it, so they
do not bound `δ*_mca`. Their effect is that a beyond-Johnson **list** bound on a smooth `2^30`
domain — the grand list challenge, lanes 01/05/10/11 — would, through DEEP/BEEP, already give a
deployable protocol without needing MCA at all. This raises the relative importance of the list
window over the MCA window for applications, and is worth stating in the contract discussion: the
sponsor's two challenges are not independent for deployment, and list progress now subsumes MCA
progress for the FRI/WHIR use case. It does not change any `δ*` value this campaign bounds.

## 2. Explicit RS over linear-size prime fields: Yuan–Zhu

### arXiv 2612.20746 v2 (2026-12-15) [body read, already digested]
Digest in `docs/kb/lit-digest-2612.20746-yuan-zhu-2026-12-16.md`. Theorem 1.1: evaluation set is
`n` consecutive powers of a **primitive** element with `p-1 > (L+1)n/2`, `L = ⌊(1-R)/ε⌋`; list
decodable to `1-R-ε`, exact line-MCA error `jL(⌊δn⌋+1)/p`. Theorem 1.3 extends to any `E` with
`|E+S| ≤ 2n` or `|E·S| ≤ 2n` (`|S| ≥ ⌈log₂ n⌉`): arithmetic progressions and **unions of
`≥ ⌈log₂ n⌉` consecutive cosets** of a 2-power-order subgroup. **A single order-`2^30` coset `H`
fails the domain hypothesis** (`|H·S| = s|H| ≈ 30n > 2n`) [C]; the method degenerates to the
trivial bound on a closed subgroup, as it must (KKH26). **Moves no smooth-coset endpoint.** It
does certify that FFT-friendly domains built from `log n` cosets escape the hardness, which is a
useful negative delimiter for the smooth-coset question.

## 3. Non-RS code families (large characteristic, capacity)

### ePrint 2026/3310 — "Elliptic Codes Beyond Johnson" (Vitto; approved 2026-12-13) [abstract]
Deterministic poly-time list decoder to capacity for full one-point elliptic-curve codes on **any
prescribed** evaluation set, `char > max{3,k}`: corrects `1-R-δ` with list `O((1-R)/ε)`, and at
most `n^{O_δ(1)}` exceptional batching scalars `z`, giving **exact-support MCA up to capacity**.
Extends to width-`t` interleavings, degree-`ℓ` batching, odd-degree hyperelliptic curves of
sublinear genus, and cyclic-subgroup elliptic divisors (ECFFT). Concrete: rate 1/4, `n = 2^18`,
list decoding and MCA to 52.52% errors, soundness `< 2^-149` over 252-bit fields.

**Which endpoint it moves: none for RS.** Genus-1 codes, not Reed–Solomon, and a large-
characteristic hypothesis. It is a strong signal that the BCPZZ/Jeronimo/DKT large-characteristic
capacity machinery now reaches explicit numbers at `n = 2^18` on arbitrary points — but the whole
difficulty of the prize is that the smooth multiplicative coset is **not** an arbitrary set and
`μ_n` carries the coset structure these methods lose on. Relevant to lane 15 (wild-padic / AG /
function-field analogue) as the closest positive-genus analogue.

### ePrint 2026/2048 — "Linear list size bounds for RS beyond the Johnson radius" (Gabizon; rev 2026-09-17) [C body read]
From the better.codes autoresearch project: RS of rate `ρ`, length `n`, over a field of
**sufficiently large characteristic**, has list size `≤ C·n` at fractional agreement `α < √ρ`,
with `C, α` depending only on `ρ`. Complements the `n^c` bounds of BCPZZ26/Jeronimo26 at agreement
`ρ+ε`.

**Which endpoint it would move: potentially the list lower ends, if the characteristic threshold
is below `2^256` at `n = 2^30` — unknown.** The agreement `α < √ρ` is only the Johnson regime
(`1-α > 1-√ρ`), so a `C·n` list there does not by itself pass Johnson for the budget `2^128`
(`C·2^30 ≤ 2^128` is easy, but the radius `1-√ρ` is below the current lower ends, which already
sit beyond Johnson). **RESOLVED 2026-12-17 by a body read** (Wayback PDF; see `gabizon-2048-body-read-2026-12-17.md`, probe `scripts/probes/s14_gabizon_2048_compare.py`): the method's best feasible agreement is `α*(ρ)` = larger root of `α²/ρ − 1 + 3(1−α)²/(4(2−ρ)) = 0` (concrete value `√ρ·(1−(1−√ρ)²/8)`). Its radii `1−α*` = 0.3101 / 0.5312 / 0.6809 / 0.7816 are **below** every blsListFloor radius (0.3207 / 0.5500 / 0.7016 / 0.8009), so it moves **no** list lower end. The characteristic threshold `p₀(ρ) = max{d(ρ), k}` is sub-`2^256` (not the binding constraint); the agreement reach simply falls short of the in-tree floors, which already use a stronger hidden-derivative interpolation. Nothing to import for lanes 05/10/11.

## 4. Unrefereed above-Johnson FRI claims (Chai–Fan) — connect to the transfer wall

### ePrint 2026/858 — "FRI Soundness Above the Johnson Bound via Threshold Halving" (Chai, Fan) [P/C body read 2026-12-17: chai-fan-858-861-body-read-2026-12-17.md]
Claims the first unconditional above-Johnson soundness for FRI/STIR/WHIR: for `RS[F,L,k]`,
`k = 2^m`, `L` with a fixed-point-free involution, every `δ ∈ (δ_J, 1-ρ)`:
`ε_FRI ≤ nR/|F| + (1-δ/2)^q`. Mechanism: Rothblum–Vadhan–Wigderson threshold halving — after one
round the protocol is in the unique-decoding regime where BCIKS locks the distance, so it is
"immune to any open-zone counterexample"; `≈2×` query overhead, claimed optimal within the CA
framework (`ε_ca(C,δ,δ) = C(n,w)/|F|`). Also "first `p`-dependent list-size bounds":
`E[M] = C(n,w)/p^c` at codimension excess `c`, sub-Poisson tail at `c=2`, and a **phase-diagram
conjecture at `c ≥ 3` predicting linear `M_true ≤ ⌊(2D-1)/c⌋`**. Half-threshold CA bound verified
in Lean 4.

**Which endpoint it moves: none as an MCA/`δ*` statement.** The query term `(1-δ/2)^q` is analysed
at **half** the distance (threshold halving), so this is a statement about FRI's end-to-end
soundness with doubled queries, not about `ε_mca(C, δ)` at radius `δ`. It does not bound `δ*_mca`.
The `p`-dependent list phase-diagram `M ≤ ⌊(2D-1)/c⌋` is the same linear-in-`n` shape this
campaign conjectures (Conjecture S); if the `c ≥ 3` conjecture were proved it would bear on the
list lower ends, but it is stated as a conjecture.

### ePrint 2026/861 — "Action–Orbit FRI Soundness Above the Johnson Radius: … `O(1)/|F|` on Plain RS" (Chai, Fan) [P/C body read 2026-12-17: chai-fan-858-861-body-read-2026-12-17.md]
Claims a rigorous `O(1)/|F|` FRI commit-phase soundness bound for **plain RS above Johnson** on
the cyclic domain, via an "action–orbit symmetry" (five-line proof, no CA, no character sums, no
list decoding). **Unconditional only for sparse adversary inputs**; for general inputs it reduces
to a single "sparse-worst-case dominance conjecture (Q2)". A universal extension to the
`(3k/2, 2k)` pencil family reduces to **one number-theory problem (Q1): non-vanishing of an
explicit norm `Norm_{K_d/ℚ}(F_d(α)) ≠ 0`** on a class-field extension of `ℚ[√-D]`,
`D = 83,860,066,393,667`, Hilbert class field of degree `≈3.4×10^6`; settled over `ℚ` at
`d ∈ {4,8}` (exact at `d=4`, msolve at `d=8`).

**Which endpoint it would move, and why to treat it with caution.** If the `O(1)/|F|` bound on a
cyclic smooth domain above Johnson held unconditionally, it would collapse the MCA windows to near
their lower ends for the sparse regime — but it is explicitly **conditional** (Q2 for general
inputs; Q1 for the pencil extension), unrefereed, and self-published, and no later paper in the
literature cites it. Most important for this campaign: **Q1 is exactly this campaign's transfer
wall.** The norm-non-vanishing `Norm_{K_d/ℚ}(F_d(α)) ≠ 0` for a cyclotomic/class-field value,
proved at small `d` and open at production `d`, is the same mechanism as the in-tree norm-descent
(`surveys/2026-11-28-transfer-norms.md`, `LowDegreeCenterListRigidity`) and the "two primes only"
obstruction (TN Prop. 2). The campaign's verdict (`surveys/2026-11-28-transfer-wall-verdict.md`)
is that this norm route cannot be closed by a characteristic-free argument because an unramified
pencil forces conditions at only two primes.

**Cross-check done here [C].** `D = 83,860,066,393,667` is **prime** (`≈ 2^46.25`;
`sympy.isprime`), so Chai–Fan's `Q1` lives on a class-field extension of the **imaginary
quadratic** field `ℚ[√−D]` (class number large, Hilbert class field degree `≈3.4×10^6` as the
abstract says). This campaign's transfer norm instead lives in the **2-power cyclotomic** field
`ℤ[ζ_{2^30}]` (degree `2^29`), with the condition at the primes above `p = P1, P2`
(`surveys/2026-11-28-transfer-norms.md`, `split-pencil-root-products.md`). **These are different
number fields** — an imaginary quadratic class field versus a 2-power cyclotomic field — so
`Q1` is a related-flavour but **distinct** norm-non-vanishing problem, not literally this
campaign's transfer norm. Consequence for the swarm: proving `Q1` would **not** directly discharge
the campaign's transfer wall, and vice versa; 861 is not a shortcut around the two-prime
obstruction. It is still worth a body read (when ePrint access is restored) to see whether its
`d ∈ {4,8}` resolution method (exact rational norm at `d=4`, msolve at `d=8`) is one the campaign's
`cubic-benefit-char0.md` could borrow at its own small-`d` cases. Lane 16 (red-team) and lane 12
(paley) should see this: the "action–orbit on the cyclic domain" is a genuinely different
mechanism (quadratic, not dyadic-cyclotomic), consistent with its being conditional on Q2.

## 5. Smaller window items (no endpoint impact; recorded for completeness)

- arXiv 2612.20259 "ListFold" [body read]: constrained MCA after three OOD checks, **Johnson
  radius only**; error `≤ (Lα+n)/q`. Nothing beyond Johnson.
- arXiv 2611.28533 Cochrane–Cochrane–Spencer [abstract]: Stepanov sumset bound
  `|A+A| ≥ |A|^{3/2}/8` for a generating subgroup `A` of `F_q^*`, `|A| < q^{2/3}`, uniform in
  characteristic. A number-theory tool for additive structure of smooth subgroups in extension
  fields; the `3/2` exponent is too weak to feed a list/MCA bound. Lanes 07/09.
- ePrint 2026/3123 EAA codes [abstract fragment]: MCA for the line generator below ≈0.37690 via
  Manzur (2026/2617). Not RS.
- arXiv 2607.10572 Gao et al. [body read]: a size-`L` list at radius `p` on a smooth domain forces
  `ε_mca ≈ (L+1)/q` on a **one-point perturbation** of the domain, not the smooth coset itself.
  Not an attack on the prize domain; same reduction shape as BCHKS25/Crites–Stewart.
- arXiv 2610.36215 AGG "RS Subspace Designs" [body read]: MCA error `O((n/ε + ε^-3)/|F|)` at
  `1-R-ε`, but on pairwise non-conjugate high-degree points chosen by search — "cannot be
  established for arbitrary evaluation points"; opposite of a smooth subgroup. Safety for a
  designed domain only.
- arXiv 2610.15815 M. Zhu [body read]: superpolynomial lists `n^{Ω(log n)}` for full-field RS over
  `F_{2^h}`, **characteristic 2 only**; attack on binary full-length domains, not prize prime-field
  smooth domains. (Analogy only for the better.codes binary track.)
- arXiv 2610.39256 Li–Xing–Yuan–Zhu [abstract]: proximity gaps for one-point AG codes; CA
  `O(ℓ²/(εq))`, MCA to `1-√ρ-η`; counterexamples on the Garcia–Stichtenoth tower. AG, not RS.
- ECCC TR26-235 = ePrint 2026/1894 KTZ [abstract]: the 1.5-Johnson bound is **tight** for general
  linear codes (an explicit family). General linear codes, not RS; no prize impact but confirms
  why the RS-specific structure is necessary to pass 1.5-Johnson.
- Peripheral (abstract/title only, no RS smooth-coset content): 2612.22665 (list-recoverable),
  2612.07795 / 2611.41680 (higher-order MDS, small dimension), 2612.01276 (rank metric),
  2611.30030 (folded RS list recovery), 2608.01965 (Isabelle STARK formalization), ECCC TR26-367
  (interleaved local testing), 2610.31922 (quasi-poly field size).

## 6. Companion challenge and community (unreviewed; not grand-challenge results)

- **better.codes** (toy protocol ABF26 Construction 6.9, `n = 2^18`-scale, not `2^30`): upper
  record ≈116.13 bits (unsafe from `δ ≈ 0.4668` at rate 1/2, since August); lower record ≈69.72
  bits (`δ ≈ 0.3145` [H]). Issue #583: a Lean proof that no lower-track certificate can exceed
  116.13 bits. These are soundness bounds for the toy protocol, not `δ*` values.
- **SlopDotCash/proximityprize** PR #693/#739 (merged 2026-11-21/22, "needs human review"):
  `δ* ≤ 1-ρ-1/256` (`1/512` at rate 1/16) on every smooth domain over `|F| < 2^256` for
  `n ≥ 256/512`; a formalization of Al Kindi's reserved-fibre construction. These are the attack
  ceilings already in the sponsor-regime bracket; consistent with the in-tree upper endpoints.
- **przchojecki/rs-mca** (no commits after 2026-07-29): a repo-only "Paper D" claims
  `δ* ≤ 1-ρ-2^-9` (`2^-10` at rate 1/16); unreviewed, states it does not resolve the prize.
- No EF blog, ethresear.ch, zkproof, or Nov–Dec 2026 talk about the prize surfaced.

## 7. Follow-ups needing ePrint PDF access (Cloudflare-blocked here)
1. 2026/3053 body: the `L < 2748` "any evaluation domain" list bound at `n=2^16` rate 1/4 and
   whether it is characteristic-independent and scales to `2^30`.
2. ~~2026/2048 body~~ **DONE 2026-12-17** (gabizon-2048-body-read-2026-12-17.md): α*(ρ) reach gives radii below every blsListFloor; moves no list endpoint.
3. ~~2026/861 body~~ **DONE 2026-12-17** (chai-fan-858-861-body-read-2026-12-17.md): Q1 lives on the Hilbert class field of the imaginary-quadratic `ℚ[√−D]` (`D=83,860,066,393,667` prime, `h=1,709,193`), a **different** field from the campaign's 2-power cyclotomic `ℤ[ζ_{2^30}]`; not the same problem, no shortcut either way. 858 body also read: threshold-halving is a 2×-query recalibration, not an MCA bound.
