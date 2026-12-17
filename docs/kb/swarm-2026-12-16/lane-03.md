# Lane 03 — Explicit RS over linear-size prime fields with optimal MCA (Yuan–Zhu, arXiv 2612.20746)

Branch: `claude/pp1216-l03-explicit-linear-field`. Report: `docs/kb/swarm-2026-12-16/reports/lane-03.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Paper:** 2612.20746. Evaluation points `1, γ, …, γ^{n-1}` for a primitive `γ ∈ F_p` (or
`0,…,n-1`); `p-1 > (L+1)n/2` gives average-radius list decoding at `1-k/n-ε` with list
`≤ L = ⌊(1-R)/ε⌋`; under a larger field bound, MCA error `≤ ℓ L (⌊δn⌋+1)/p` for degree-`ℓ`
curves, and one curve attains it. Proof via a **weakened subspace-design condition**.

**Why it matters.** A smooth domain is also a geometric progression `1, ω, …, ω^{n-1}`, but
with `ω` of order exactly `n` rather than primitive. If the proof only needs the ratio to
have order above a threshold, find that threshold; if it needs order `> n`-ish (so the
progression does not wrap), the subgroup is exactly the boundary case and the failure mode
is informative. An error bound `ℓ L (δn+1)/p` at production would be near-optimal for (A).

**Do:**
1. Read the proof and isolate precisely where primitivity (or large order) of `γ` is used.
   State the weakest order hypothesis under which each lemma survives.
2. Test the weak subspace-design condition on `μ_n` directly: exact probes over prime
   fields for small `n = 2^s`, sweeping `p` (small-field discipline), comparing the
   wrapped (order `n`) and unwrapped (order `> n`) progressions. Record where the design
   condition first fails and whether the failure produces an actual MCA-bad curve.
3. Cosets: the prize domain may be a coset `g·μ_n`. Check which statements are coset-invariant.
4. If the subgroup case fails, quantify by how much: a degraded but explicit bound at
   `2^30` may still beat a current endpoint. If it survives, write the theorem and
   formalize the consumer with the paper's lemma as an explicit hypothesis, then attack the
   hypothesis itself in Lean.
5. The tightness curve in the paper is an **upper-endpoint** construction: instantiate it at
   the prize rates and compare with the repo's upper endpoints.
