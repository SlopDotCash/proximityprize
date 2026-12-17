# Lane 08 — Vinogradov systems in finite fields, decoupling, polynomial configurations

Branch: `claude/pp1216-l08-vinogradov-decoupling`. Report: `docs/kb/swarm-2026-12-16/reports/lane-08.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2611.34837 (Lewko: Vinogradov system of degree `k` in `2s` variables over
`A ⊂ F_q`, `|A| ≥ q^ρ`, has `≤ |A|^{2s} q^{-k/2-η}` solutions for `ρ > 1/(k+1)`; sharp at
`1/(k+1)`; two-source extractors); 2611.39850 (local square-root cancellation for quartic
Weyl sums, Demeter's conjecture on positive boxes); 2611.40098 (systems of quadratic forms,
circle method); 2609.13891 (polynomial corners in `F_p^2`).

**Target (C).** The open rung window is the deep DC-subtracted energy at depth `r ~ log p`
(`_G81DeepRungDCRecovery.lean` seals `r` once `(2r-1)!! ≥ |G|^r`). High-moment energies of
`μ_n` are solution counts of additive systems in subgroup variables — the same shape as
mean-value/Vinogradov counts.

**Do:**
1. Translate the depth-`r` DC-subtracted energy of `μ_n` into a system count and compare
   with the Vinogradov system. The moment curve `(x, x², …, x^k)` restricted to `μ_n` has
   power sums that vanish for `n ∤ j`: work out what Lewko's theorem and method say for
   `A = μ_n` and for unions of cosets, and note that his field is `F_{p^n}` with `p` fixed —
   determine what survives in prime fields at thinness `θ ≈ 0.12–0.19`, where
   `ρ > 1/(k+1)` forces `k ≥ 5…8`.
2. Decoupling/efficient congruencing in finite fields: is there a nested-efficient-congruencing
   argument along the 2-adic tower of `μ_n` giving square-root-scale control at depth
   `r ~ log p`? Probe the deep energies exactly for small `n` and compare with Wick
   `(2r-1)!!·n^r`.
3. Formalize whatever exact identity or bound survives; log the rest as no-gos.
4. Then creative alternatives: mean-value methods on the tower, extractor-style
   (two-source) reformulations of the cross-arc functional.
