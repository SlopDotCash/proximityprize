# ePrint 2026/2048 (Gabizon) body read — does not move any list lower end

**Date:** 2026-12-17. **Evidence:** [C] (exact arithmetic, `scripts/probes/s14_gabizon_2048_compare.py`)
over a [P] body read of the paper. Obtained via the Wayback Machine snapshot of the ePrint PDF
(`web.archive.org/web/20260919192511/https://eprint.iacr.org/2026/2048.pdf`, 448 KB, 15 pp), since
`eprint.iacr.org` itself is Cloudflare-walled from automated clients. This supersedes the
[abstract]-level entry in `lit-digest-2026-12-17-window.md`.

## The paper

A. Gabizon, "Linear list size bounds for Reed-Solomon beyond the Johnson radius", ePrint 2026/2048
(rev. 2026-09-17). A short note (15 pp) re-deriving the better.codes "hidden derivative" idea in its
simplest form: a trivariate interpolant `Q(X, Y, Z)` forced to vanish on the jet curve
`(X, f(X), f'(X))` — i.e. using only the **first** derivative of `f`, versus the many derivatives of
[BCPZZ26]/[Jer26]. Goal stated in the intro: illustrate the idea simply and get a **linear** (not
unspecified-polynomial) list bound, going only "a bit beyond Johnson".

### Main theorem (Thm 1)

Fix `0 < ρ < 1`. There are a constant `α` and integers `d, C` depending only on `ρ`, with
`ρ < α < √ρ`, such that for all `k ≤ n` with `k/n ≤ ρ`, every prime `p > max{d, k}`, every
`q = p^t > n`, and every `x, y ∈ F_q^n`:

    |agree_α(RS_k, x, y)| ≤ C·n.

### The explicit constants (extracted from the proofs)

- **Agreement reach.** Interpolation (Lemma 4.5) succeeds for any `α` in the band `(α*(ρ), √ρ)`,
  where `α*(ρ)` is the larger root of
      g(α) = α²/ρ − 1 + 3·(1−α)² / (4·(2−ρ)) = 0.
  `α*` is the method's best (smallest) feasible agreement, i.e. the **largest** relative radius
  `1−α` it can prove. The paper's named concrete choice is
      α_concrete(ρ) = √ρ · (1 − (1−√ρ)²/8),
  strictly inside the band. Both are strictly **above** `ρ` (capacity agreement) and strictly
  **below** `√ρ` (Johnson agreement): a genuine but small step beyond Johnson.

- **Characteristic threshold.** `p_0(ρ) = max{d(ρ), k}`, where `d = deg_{Y,Z}(Q)` is a constant
  depending only on `ρ` (Thm 4 needs `char > max{d,k}`; Claim 5.5 needs `char > d`; §5 assumes
  `p > k`). The note does not pin a numeric `d(ρ)`: `m` is taken "large enough" to absorb the
  `O(m²)` error terms, and `d = O(m/ρ)`. Whatever its value, `d(ρ)` is independent of `n, k`.

- **List-size constant.** `C = 2ρ·d·(d + (1−ρ)/(α−ρ))` (final calc of Thm 4, using `2k−3 ≤ 2ρn`).

## Comparison with SponsorRegimeBracketV3.blsListFloor (the point of the body read)

`blsListFloor` stores relative radii `0.3207 / 0.5500 / 0.7016 / 0.8009` for rates
`1/2, 1/4, 1/8, 1/16`. A list bound at agreement `α` is a bound at relative radius `R = 1−α`;
Gabizon beats a floor iff his provable radius exceeds the floor radius. Using the best reach `α*`
(and, more weakly, the concrete `α`):

| rate | ρ | Johnson R=1−√ρ | Gabizon R* = 1−α* | Gabizon R_concrete | blsListFloor R | beats floor? |
|------|------|------|------|------|------|------|
| 1/2  | 0.5000 | 0.29289 | **0.31010** | 0.30048 | 0.3207 | **no** |
| 1/4  | 0.2500 | 0.50000 | **0.53121** | 0.51562 | 0.5500 | **no** |
| 1/8  | 0.1250 | 0.64645 | **0.68091** | 0.66492 | 0.7016 | **no** |
| 1/16 | 0.0625 | 0.75000 | **0.78155** | 0.76758 | 0.8009 | **no** |

**Verdict.** The result does **not** move any list lower end. At every rate the existing in-tree
floor is ~1–2 points of relative radius *more* beyond-Johnson than Gabizon's best possible reach
`α*`. This is consistent with the campaign's own note that the in-tree lower ends are "limited by
hidden-derivative interpolation": they already use a stronger (more-derivative, site-adapted)
version of exactly this idea, so the single-first-derivative note sits strictly inside them.

The characteristic is **not** the binding constraint. `p_0(ρ) = max{d(ρ), k}` is comfortably
sub-`2^256` in the sponsor regime (`k ≤ 2^30`-ish, `d(ρ)` a modest constant, `p ≥ 2^128`); had the
agreement beaten a floor, the characteristic would have been fine. The reach `α*` itself is what
falls short, and it does so by a fixed margin that no choice of `α` inside the feasible band closes
(the band's lower endpoint `α*` is already used in the table). So no conditional Lean hypothesis is
warranted — there is nothing to import that would improve a floor.

## For lanes 05/10/11

Nothing to import from 2026/2048: the best agreement the note's method proves,
`α*(ρ) = larger root of α²/ρ − 1 + 3(1−α)²/(4(2−ρ)) = 0`, gives radii below every current floor.
The DEEP/BEEP reductions (2026/3053, 2026/2930) would turn a *better* beyond-Johnson list bound
into a deployable protocol, but this note does not provide one. The jet-curve + Bézout +
differential-equation argument (Lemmas 5.1–5.4: all derivatives of a regular root are rational in
`(f, f')`, so each `A_i` curve meets an irreducible `T` in `≤ (2k−3)·d·deg(T)` points) is a clean
write-up of the better.codes mechanism and may be worth reading for technique, but it is strictly
weaker in reach than the in-tree floors.
