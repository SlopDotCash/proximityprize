# FB / galois-transversality (2026-09-06): the "0.22 vs 0.25" seam has ZERO width — the Parseval-sharp single-relation ceiling IS the G82 CRT threshold (genuine obstruction, not slack)

Lane: Fable research lane `galois-transversality` (tracker SlopDotCash/proximityprize #164),
worktree branch `claude/fable-galois-transversality-2026-09-06`.
Products: `ArkLib/Research/ProximityGap/Frontier/_FBGaloisTransversalitySharpCeiling.lean`
(9 declarations, all `[propext, Classical.choice, Quot.sound]`, no `sorryAx`; Mathlib-only
analytic core, welded to `_OCPieceBHeightNormCeiling` and `_G82TransversalityCRTThreshold`),
probe `scripts/probes/fb_galois_transversality.py` (exact integer / modular arithmetic in every
gate), DISPROOF_LOG entry `[1-FB-galois-transversality-zero-width]`.

**Verdict (one line).** The doctrine-v2 seam "height ceiling ≈ 0.22·n/log n vs requirement
≈ 0.25·n/log n" is not a near-miss: after removing the one genuine slack in the assembly (the
ℓ¹ triangle inequality, lossy by exactly a factor 2 in the exponent), the single-relation
coverage ceiling becomes `(n/4)·log 6/log p`, which is *identically* the G82 CRT contradiction
threshold `crtThreshold n p`. The seam therefore has zero width: no support-6 relation and (G86H +
G87V) no full-rank family can ever carry common coverage strictly above the threshold, so the CRT
amplification can never fire and the transversality route cannot supply the anti-coincidence input
(r369 piece (b)) in principle. **Genuine obstruction (option (b)); doctrine v3's closure of source
#1 is confirmed and sharpened to an exact pin.** CORE remains OPEN / ON-BGK.

---

## 1. The two numbers, reconstructed exactly

Gauge: `R = ℤ[ζ_n]`, `n = 2m` a power of two, `φ(n) = m`, `p ≡ 1 (mod n)` (totally split into the
`m` degree-one primes `𝔭_a = (p, ζ − g^a)`, `a` odd). A depth-3 census relation is
`β = Σ_j c_j ζ^j ≠ 0` with reduced coefficient vector `c ∈ {0, ±1}^m`, six nonzero entries
("no-fold"; a fold `ζ^j − ζ^{j+m} = 2ζ^j` gives entries `±2`, the "folded" class). Its coverage
`cov(β) = #{a : β ∈ 𝔭_a}` = number of distinct embeddings at which it vanishes mod `p`; distinct
degree-one primes dividing `β` give `p^{cov} ∣ N(β)` (the OC-PIECEB certificate identity).

| number | object | statement | source |
|---|---|---|---|
| **0.224·n/ln n** ("≈0.22") | single-relation height ceiling, ℓ¹ form | `|σ_a β| ≤ Σ|c_j| = 6` at each of `m` embeddings ⟹ `|N(β)| ≤ 6^{n/2}` ⟹ `cov·ln p ≤ (n/2)·ln 6`; at `p = n⁴`: `(ln 6/8)·n/ln n = 0.2240·n/ln n` | OC-PIECEB `valuation_log_ceiling` (H = 6, φ = n/2); G82 `heightCoverageCap` |
| **0.112·n/ln n** | CRT contradiction threshold (the only exact "requirement" ever formalized in this gauge) | full-rank `d×d` support-6 family with common coverage `s`: `p^s ∣ det`, `det² ≤ 6^d` (Hadamard) ⟹ `s·ln p ≤ (d/2)·ln 6`; at `d = φ(n) = n/2`, `p = n⁴`: `(ln 6/16)·n/ln n = 0.1120·n/ln n` | G82 `crtThreshold`, `crtThreshold_eq_half_heightCap`; G83/G86H/G87V `censusFence_of_vanishing_rows` |
| **0.25·n/ln n** ("≈0.25") | the v2 "requirement" | **no surviving derivation** in the tree (commit `9a3051a9d`, 2026-07-10 13:25, adds only the prose). Numerically `0.25·n/ln n = n/ln p` at `p = n⁴`: the coverage at which a certificate reaches size `e^n`. It was superseded within hours by G82's exact `0.112` (same author/day), which sits *below* the ℓ¹ ceiling — hence G82's "coverage-blocked, NOT height-blocked" | doctrine v2 §3 item 1 only |

So the honest reconstruction of the v2 sentence is: **ceiling (ℓ¹) = 2 × threshold**, i.e.
`heightCoverageCap = 2·crtThreshold` (G82). The seam in one inequality, one gauge:

> **(SEAM)** For a full-rank support-6 family `F ⊂ ℤ[ζ_n]` with common coverage `s(F)` at
> degree-one primes above `p`: `s(F)·ln p ≤ (n/4)·ln 6`. The forcing direction needs some `F`
> with `s(F)·ln p > (n/4)·ln 6`; the fence direction says none exists.

## 2. The verdict: (b) genuine obstruction — the one slack, once removed, closes the gap to zero

The candidate slacks named in the lane brief, each checked:

| candidate slack | status | why |
|---|---|---|
| lossy ℓ¹ triangle bound on `|σ_a β|` | **REAL, exactly a factor 2 in the exponent — and removing it HURTS the forcing direction** | Parseval over the primitive `2m`-th roots: `Σ_a |σ_a β|² = m·Σ_j c_j²`; AM–GM: `|N(β)|² ≤ (Σ_j c_j²)^m`, i.e. `|N(β)| ≤ 6^{n/4}` for no-fold support-6. Hence `cov·ln p ≤ (n/4)·ln 6 = crtThreshold` **exactly** (`support_six_coverage_le_crtThreshold`, `sharpSingleRelationCap_eq_crtThreshold`, `rfl`). |
| crude multiplicity invariant (`v_p(N) ≥ cov`) | no slack in the direction that matters | `v_p(N) = Σ_a v_{𝔭_a}(β) ≥ cov`; equality is the generic case (measured exactly in OC-PIECEB); a strict inequality only lowers `cov` further. |
| ignoring the ± antipodal pairing | none | an antipodal pair `ζ^j + ζ^{j+m}` vanishes identically in char 0 and is excluded from the census; the folded class (`±2` entries, `Σc² ≤ 12`) gets the cap `(n/4)·ln 12/ln p = 0.155·n/ln n` — still below the ℓ¹ number, still `O(n/ln p)` (`folded_support_six_coverage_log_ceiling`). |
| ramified / inert prime structure | none available | `p ≡ 1 (mod n)` is totally split (all `m` primes degree one, unramified); the only ramified prime of `ℚ(ζ_n)` is `2 ≠ p`. |
| using only one of several embeddings | none | OC-EQUI: the full census is Galois-stable and *equidistributed* across all `m` embeddings, but each conjugate is a different relation; **common** coverage of a family is what CRT needs, and G88V's rank fence (`rank + s ≤ d`) prices it one-for-one — at primitive cells measured common coverage is 1. |
| union bound over relations | not used anywhere in the CRT gauge | the fence is a single determinant statement, no union. |

Conclusion: the only slack is on the ceiling side, and closing it pins `ceiling = threshold`. The
"within constants" reading was an artifact of comparing a lossy bound with an undocumented number.

**What the closed seam implies for CORE (task item 3).** Nothing becomes dischargeable: the seam
closes as a *no-go for the CRT/height/multiplicity route*, not as a certificate. In particular
none of `DCEnergyBound` (G81 window `r ~ log p`), `TripleConvEnergyBound` (§33 r = 3 rung),
`UniformSylvesterInjective` (SW1-refuted anyway), or the G80Z/G97 prefix-deviation consumer is
touched. What remains is exactly doctrine v3 §2: the atom (non-Fourier anti-concentration of
`{g^j mod p}`), reachable only through a new chaining metric, construction-side tail exclusion, or
head-on. In the `W_r` gauge SW1/TRANSV (`_SW1_TRANSV_HeightCeiling.lean`,
`height_model_cannot_certify_core`) already shows that *any* height / norm-divisibility /
multiplicity / Galois-symmetry input — including this sharpened one, since `H = 6^{n/4} ≥ p` at
prize shape — is satisfied by a model where CORE fails; the present note settles the CRT gauge
where the two v2 numbers actually live.

## 3. Lean content (`_FBGaloisTransversalitySharpCeiling.lean`)

| declaration | statement | role |
|---|---|---|
| `sum_zpow_mul_conj_zpow` | `Σ_{t<m} ζ^{(2t+1)j}·conj(ζ^{(2t+1)k}) = m·[j=k]` for `ζ` a primitive `2m`-th root | orthogonality |
| `parseval_evalOdd` | `Σ_{t<m} |E_t(c)|² = m·Σ_j |c_j|²`, `E_t(c) = Σ_j c_j ζ^{(2t+1)j}` | Parseval |
| `normSq_normProd_le_pow` | `|∏_t E_t(c)|² ≤ (Σ_j |c_j|²)^m` | **the envelope** (halves the FS16 `(Σ|c_j|)^m` exponent for `±1` data) |
| `parseval_envelope_attained` | equality at `c = 2δ₀` (`ζ⁰ − ζ^m = 2`) | archimedean side sharp |
| `sharp_coverage_log_ceiling` | `p^k ∣ N`, `N ≠ 0`, `N = ∏_t E_t(c)`, `Σ|c_j|² ≤ S` ⟹ `k·ln p ≤ (m/2)·ln S` | arithmetic consumer (uses OC-PIECEB `pow_dvd_le_of_ne_zero`) |
| `support_six_coverage_le_crtThreshold` | `Σ|c_j|² ≤ 6` ⟹ `k ≤ crtThreshold (2m) p` | **HEADLINE** |
| `sharpSingleRelationCap_eq_crtThreshold` | `(n/4)·log 6/log p = crtThreshold n p` (`rfl`) | zero width |
| `sharpSingleRelationCap_eq_half_heightCoverageCap` | `= heightCoverageCap n p / 2` | the factor 2 was the ℓ¹ loss |
| `folded_support_six_coverage_log_ceiling` | `Σ|c_j|² ≤ 12` ⟹ `k·ln p ≤ (m/2)·ln 12` | folded class |

Instantiation documented, not formalized (same scope as OC-PIECEB/G82): `∏_{t<m} E_t(c)` is the
field norm `N(β)` for `m` a power of two, and `cov` distinct degree-one primes dividing `β` give
`p^{cov} ∣ N(β)`. The probe checks the identity `|N| = ∏_t |E_t|` exactly (Bareiss determinant vs
float product, `|diff| < 10⁻¹³` in `ln`) on the argmax vectors.

## 4. Probe (`scripts/probes/fb_galois_transversality.py`, exact arithmetic; `--quick` ≈ 1 s, full run n ≤ 64)

**Part 0 — the numbers** (units of `n/ln n`; `ln 6/8 = 0.2240`, `ln 6/16 = 0.1120`):
`p = n⁴`: ℓ¹ ceiling 0.2240, sharp cap 0.1120, `n/ln p` 0.2500, for every `n`. At the prize prime
`p = n·2^128`, `n = 2^30`: ℓ¹ 0.1701, sharp 0.0851 (absolute sharp cap `4.39·10⁶ ≈ n/244`
embeddings — the ceiling allows millions of common embeddings, so the block is never height).

**Part A — envelope tightness (all no-fold support-6 vectors, float ranking, exact argmax):**

| n | m | #vectors | max `ln|N| / ((m/2) ln 6)` (sharp) | max `ln|N| / (m ln 6)` (ℓ¹) | mean (sharp) | argmax `|N|` exact | `|N|/6^{m/2}` |
|---|---|---|---|---|---|---|---|
| 16 | 8 | 896 | **0.9838** | 0.4919 | 0.704 | 1154 | 0.890 |
| 32 | 16 | 256,256 | **0.9838** | 0.4919 | 0.710 | 1,331,716 | 0.793 |
| 64 | 32 | 28,998,144 | **0.9838** | 0.4919 | 0.706 | 1,773,467,504,656 | 0.629 |

The no-fold class comes within 2 % (in the exponent) of the Parseval envelope and sits at
*exactly half* the ℓ¹ envelope (the same maximal ratio `0.9838` at `n = 16, 32, 64`: the extremal
configuration is scale-free, positions `{11,15,19,23,27,31}` at `m = 32`); the folded class attains
the envelope **exactly** (`|N| = 12^{m/2}`: `20736 = 12⁴` at `m = 8`, `429981696 = 12⁸` at
`m = 16`, `184884258895036416 = 12¹⁶` at `m = 32`, integer-exact — the AvRH `b(6)² = 12`
maximizers `c = (2, ·, ·, ·, −2, ·, ·, ·, −2, …)`). So the sharp ceiling cannot be lowered by any
archimedean argument in the bounded-height class; the ℓ¹ ceiling was slack by the full factor 2.
The mean `≈ 0.70–0.71` matches FS7's `E[ln|N|] → 0.35·(m ln 6)` exactly.

**Part B — exact coverage census, every no-fold vector, every odd embedding.** The two ceilings
predict different windows for `cov ≥ 2`: sharp permits it only for `p ≤ 6^{m/4}`, ℓ¹ for
`p ≤ 6^{m/2}`. Measured (`n = 32`, `m = 16`, gates `1296` / `1,679,616`):

| window | primes `p ≡ 1 (32)` tested | census members with `cov = 2` |
|---|---|---|
| both permit (`p ≤ 1296`) | 97, 193, 257, 353, 449, 577, 641, …, 1249 | 448, 112, 64, 96, 0, 16, 0, …, 0 (all `cov ≤ 2`; `cov = 2` dies out by `p ≈ 600`, `max cov = 1` from 641 on) |
| ℓ¹-only (`1297 ≤ p ≤ 1.68·10⁶`) | 41 primes, 1409 … 1,600,033 | **0 at every prime** |
| neither | 1,700,129 | 0 |

and at `n = 16` (`m = 8`, sharp gate 36): `cov = 2` occurs exactly at `p = 17` (24 of 48 census
members) and never for `97 ≤ p ≤ 1361` (ℓ¹-only window up to 1296: 0 events at 23 primes).
At `n = 64` (`m = 32`, gates `1,679,616` / `2.82·10¹²`; pool 28,998,144; full run 52 s):

| `p` | census (`cov ≥ 1` at `a = 1`) | max cov | `#cov ≥ 2` | sharp allowance | window |
|---|---|---|---|---|---|
| 193 | 150,784 | 4 | 25,184 | 5.45 | both |
| 257 | 113,376 | 4 | 14,496 | 5.17 | both |
| 449 | 64,192 | 3 | 4,896 | 4.69 | both |
| 577 | 49,504 | 4 | 2,624 | 4.51 | both |
| 641 / 769 | 44,224 / 38,176 | 2 | 2,272 / 1,952 | 4.44 / 4.31 | both |
| 20,161 | 1,440 | 2 | 32 | 2.89 | both |
| 264,961 (r369 canonical cell) | 128 | **1** | 0 | 2.30 | both |
| 300,481 … 1,300,097 (10 primes) | 0–544 | ≤ 1 | 0 | 2.0–2.3 | both |
| 1,700,161; 16,777,601 (`≈ n⁴`) | 0 | 0 | 0 | 2.00 / 1.72 | ℓ¹-only |

Every measured `max cov` is `≤ ⌊sharp allowance⌋` (no violation anywhere, `cov = 4 ≤ 5` at
`p = 193`), `cov ≥ 2` disappears by `p ≈ 3·10⁵` although permitted by height up to `1.68·10⁶`,
and the ℓ¹-only window is empty. Census sizes are quantized in rotation-orbit units of `m`
(`128, 64, 544, 32, 32, 0, 0, 32, 0, 32, 0` at `p = 2.6·10⁵ … 1.7·10⁶`), so the accident heuristic
reads `≈ (pool/p)/m` orbits — `≈ 0.9` orbits at `p ≈ 10⁶`, where `0` or `1` orbit is observed
(an independent meet-in-the-middle recount at `p = 1,000,193` gives `0`, confirming the numpy
census). This is bare accident statistics, exactly doctrine v3's reading.
No cell anywhere violates the sharp ceiling (`max cov ≤ ⌊(m/2) ln 6/ln p⌋` throughout), while the
ℓ¹-only window — where the OC-PIECEB number would have allowed `cov = 2` — is empty at every
prime. **The sharp ceiling is the true law; the data confirm the theorem and the slack.**
Note the cells `n = 32`, `p ∈ {97, 193, 257, 353, 577}` are the first recorded per-relation
`cov = 2` events at *primitive* embeddings (the G82 addendum / G88V cells `p ≥ 641` all have
`max cov = 1`, consistent with the table); they sit exactly where the sharp ceiling permits them and
are accident-statistics (`#events ≈ census·(m−1)/p`), not structure.

**p-scaling.** Coverage-2 events decay like `census·(m−1)/p ∝ pool/p²` and vanish before the sharp
gate; at prize shape `p = n⁴ ≫ 6^{m/4}` for `n ≤ 64` they are impossible by theorem, and for
`n ≥ 128` (where `6^{n/8} > n⁴`) they are permitted by height but occur at accident rates
`≈ n^{−4}`-suppressed per relation. Small-cell verdicts here are consistent in direction at every
`p` tested and are corroborated by the theorem; nothing transfers to `n = 2^30` beyond the theorem
itself (which is `n`-uniform).

## 5. Evidence class (dossier v4 §6)

* **Unconditional component:** `normSq_normProd_le_pow` (Parseval–AM–GM envelope) and its
  consumers, Mathlib-only, `n`-uniform.
* **Exact pin:** `sharpSingleRelationCap = crtThreshold` (`rfl`), `= heightCoverageCap/2`; the
  seam width is zero.
* **Refutation / no-go:** of the reading "the 0.22 vs 0.25 gap is slack to be recovered"; the CRT
  transversality route cannot fire in principle (with G86H/G87V for families).
* **Computational evidence:** Parts A/B (exact integers / exact modular arithmetic; floats only
  rank the archimedean maximum and are exact-verified at the argmax).
* **Open residual (unchanged):** the atom — non-Fourier anti-concentration of the smooth subgroup.
  No bound on `M(μ_n)`; no named Prop in `Frontier/` becomes dischargeable.

## 6. Reproduction

```bash
# Lean (lock-free; needs the two Mathlib-only prerequisites elaborated into a private olean dir):
fable-lean.sh <PRIV> <worktree> ArkLib/Research/ProximityGap/Frontier/_G82TransversalityCRTThreshold.lean --olean
fable-lean.sh <PRIV> <worktree> ArkLib/Research/ProximityGap/Frontier/_OCPieceBHeightNormCeiling.lean --olean
fable-lean.sh <PRIV> <worktree> ArkLib/Research/ProximityGap/Frontier/_FBGaloisTransversalitySharpCeiling.lean
# (or scripts/pg-iterate.sh on the file in a warmed checkout)
# Probe:
nice -n 10 python3 scripts/probes/fb_galois_transversality.py --quick   # ~1 s, n <= 32
nice -n 10 python3 scripts/probes/fb_galois_transversality.py           # adds n = 64
```

## 7. Recommendation

Retire the "0.22 vs 0.25" phrasing wherever it is cited (doctrine v2 §3(1) is superseded: the
correct statement is "ceiling = threshold exactly"). Do not re-attack the transversality seam for
certificate output (doctrine v3 §3 stands, now with an exact pin). The Parseval–AM–GM envelope and
the orthogonality lemma are Mathlib-upstreaming candidates alongside the G86 Hadamard inequality.
