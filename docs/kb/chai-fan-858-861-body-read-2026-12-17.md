# Chai–Fan ePrint 2026/858 and 2026/861 — body read (confirms and sharpens the abstract digests)

**Date:** 2026-12-17. **Evidence:** [P] body read + [C] cross-check. Both PDFs obtained via the
**Wayback Machine** (eprint.iacr.org is Cloudflare-walled):
`web.archive.org/web/20260529122307/.../2026/858.pdf` (474 KB) and
`web.archive.org/web/20260505082815/.../2026/861.pdf` (355 KB). This upgrades the [abstract]-level
entries in `lit-digest-2026-12-17-window.md` §4; the earlier digest's conclusions hold. Both are
self-published (IoTeX Network), unrefereed, and uncited by later literature. **Neither moves a
worst-case list or MCA window endpoint at the sponsor's parameters.**

## 2026/861 "Action–Orbit FRI Soundness Above the Johnson Radius" — precise closure status

**Theorem 2.1 (Action–Orbit), read in full — correct and elementary.** For a two-monomial pencil
`h_α(z) = z^a + α z^b` on a cyclic subgroup `L_n ⊂ F_q^*`, `dist(h_α, RS_k(L_n)) = dist(h_{αμ^{b−a}},
RS_k(L_n))` for every `μ ∈ L_n`. Five-line proof (permutation invariance of Hamming distance under
`z↦μz`; `RS_k` closed under `z↦μz`; algebraic factoring `h_α(μz)=μ^a h_{αμ^{b−a}}(z)`; scalar
invariance of distance). Hence the bad-α set is a union of `⟨ω_n^{b−a}⟩`-orbits of size
`n/gcd(b−a,n)`, and (Cor. 2.3, affine pencils) the bad-α count is `≤ m·n/gcd(r,n) + 1_{α=0 bad}`,
where `m` = number of distinct bad projective-ratio orbits. The theorem is sound and genuinely
CA-free; **all the content and all the conditionality live in bounding `m` (= the `K_ρ` constants).**

**The deployment claim (Conjecture 1.1: `ε_ca(f) ≤ K_ρ/q`, `K_ρ ∈ {10,28,56}` at `ρ ∈
{1/4,1/2,1/8}`) is a composite of three layers (Remark 1.2):**
- **Layer 1 — 3-position-sparse `f̂`** (inverse DFT has exactly three nonzero coordinates):
  **unconditional** at the verified panels (Thms 5.4, 5.15, 5.18). `K ≤ 10` at `ρ=1/4` for all `n_0`;
  `K ≤ 28` at `ρ=1/2` and `K ≤ 56` at `ρ=1/8` at base scale; **rate-1/8 deployment lift open.**
- **Layer 2 — universal-`h` via the `(3k/2, 2k)` pencil family:** reduced to **Q1 = Conjecture 4.12**
  (`R_d ≢ 0` on a prime variety `V_d^prim`, `d = 2^j`), i.e. `Norm_{K_d/Q}(F_d(α)) ≠ 0` on a
  class-field extension of `Q[√−D]`. **Settled over `Q` at `d ∈ {4,8}`** (`d=4`: exact
  `Norm_{K_4/Q}(F_4(α)) = 88798417/8100 ≠ 0`; `d=8`: msolve RUR, `vdim = 1`). **Open at `d ≥ 16`**,
  and the auxiliary "chain self-similarity" hypothesis `(∗)_d` is itself rigorous only at `d ∈ {4,8}`,
  conjectural at `d ≥ 16` (Remark 4.13).
- **Layer 3 — general `f` at `ρ=1/4`:** local closure **rigorous** (Thms 7.7, 7.8: cyclotomic
  tail-classification over `Z[ζ_16]` + unconditional root-count scale-lift to `n = 4k` in odd
  characteristic); global step **open = Q2 = Conjecture 7.1** (sparse-worst-case dominance: arbitrary
  `f` dominated by its 3-position-sparse witnesses), exact-verified at `(32,8)` over
  `q ∈ {97,193,257}`, `C(32,8) = 10,518,300` information sets, 4,586,096 support-prime certs,
  **0 primitive counterexamples**.

**Net:** only Layer 1 (sparse inputs) is unconditional; the full above-Johnson `O(1)/|F|` claim rests
on Q1 (`d ≥ 16`) and Q2. The abstract digest's "conditional, unrefereed" verdict is confirmed at the
theorem level.

**Transfer-wall comparison (confirmed, body-level).** Q1's norm lives on the Hilbert class field of
the **imaginary-quadratic** field `Q[√−D]`, `D = 83,860,066,393,667` — **verified prime, 47-bit,
`D ≡ 3 (mod 4)`** (fundamental discriminant `−D`), with class number `h(Q[√−D]) = 1,709,193` (the
paper's PARI/GP `bnfinit`) and Hilbert class field degree `≈ 3.4×10^6` (ruling out naive Hecke
L-value descent, §8). The campaign's transfer norm instead lives in the **2-power cyclotomic** field
`Z[ζ_{2^30}]` (abelian over `Q`, degree `2^29`), with conditions at the primes above `P1/P2`
(`surveys/2026-11-28-transfer-norms.md`). These are **different number fields** (a huge-class-number
imaginary-quadratic class field vs an abelian 2-power cyclotomic field). **So proving Q1 does not
discharge the campaign's two-prime transfer wall, and vice versa** — 861 is not a shortcut around it.
The `d ∈ {4,8}` resolution recipe (exact rational norm at `d=4`; multi-threaded `msolve` RUR at
`d=8`) is a concrete small-`d` method lanes 07/08 (`cubic-benefit-char0.md`) could borrow at their
own small-degree cases.

## 2026/858 "FRI Soundness Above the Johnson Bound via Threshold Halving"

**Main bound (A):** for `RS[F,L,k]`, `k = 2^m`, `L` with a fixed-point-free involution, every
`δ ∈ (δ_J, 1−ρ)`: `ε_FRI ≤ nR/|F| + (1−2δ)^q` (body; the window digest's `(1−δ/2)^q` was the
abstract's rendering). **Mechanism = threshold halving (RVW13):** recalibrate the query parameter so
that after one FRI round the protocol sits in the **unique-decoding** regime, where BCIKS locks the
distance — hence "immune to any open-zone counterexample." This is a protocol-level **query
recalibration (≈2× queries), not a proximity-gap/MCA bound**: it sidesteps the above-Johnson MCA
question rather than bounding `ε_mca(C,δ)` at radius `δ`. It moves **no** `δ*` endpoint. (B) The
`≈2×` overhead is argued optimal within the CA framework (`ε_ca(C,δ,δ) = C(n,w)/|F|`, Thm 7,
exponential in `n`, vacuous at FRI scale). (C) List-size results are **average-case**:
`E[M] = C(n,w)/p^c` at codimension excess `c ≥ 1` (Cor. 28), sub-Poisson tail at `c=2` (Thm 39), and
the **deployment regime `c ≥ 3` is Conjecture 41** (phase-diagram, predicting linear
`M_true ≤ ⌊(2D−1)/c⌋`). So the only worst-case-shaped statement is conjectural; nothing establishes a
worst-case beyond-Johnson list bound at the sponsor's parameters.

## Bottom line for the swarm

Both papers confirm the campaign's framing: above-Johnson soundness for *deployed FRI* can be
obtained either by paying `~2×` queries to stay in unique decoding (858) or by an elementary
orbit symmetry whose quantitative payoff is unconditional only for sparse inputs (861) — but **neither
produces an unconditional worst-case MCA or list bound on plain RS at radius `δ ∈ (δ_J, 1−ρ)`** for
general inputs at the sponsor's `(n=2^30, |F|<2^256, budget 2^128)`. Lane 12 (paley): the action-orbit
is a multiplicative-subgroup geometric-progression symmetry, the same orbit-closure the campaign's
dyadic/pullback attacks already use implicitly; 861 adds no new radius. Lane 16 (red-team): the open
Q1 (`d≥16`) + `(∗)_d` + Q2 chain is exactly where to stress-test any future deployment claim.
