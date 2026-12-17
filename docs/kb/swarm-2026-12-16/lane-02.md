# Lane 02 — Hidden-derivative list decoding (Jeronimo 2609.05870, list half) and rank-metric capacity proofs

Branch: `claude/pp1216-l02-hidden-derivative-ld`. Report: `docs/kb/swarm-2026-12-16/reports/lane-02.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2609.05870 (list size `n^{O_γ(1)}` independent of `q` at radius `1-k/n-γ`, plus
bounded-input-list recovery); 2612.01276 (random Gabidulin codes reach capacity over any
base field); 2612.18372 (random puncturings of MRD codes, a Schwartz–Zippel lemma by
additive polarization).

**Target (B).** The list challenge wants list size `≤ 2^-128·|F|` for interleaved smooth RS.
A field-independent `n^{C}` list bound gives this as soon as `n^C ≤ 2^-128·q`.

**Do:**
1. Extract the explicit list-size exponent `C_list(γ, ρ)` from 2609.05870 and the largest
   radius it certifies at `n = 2^30` for each prize rate and each `q < 2^256`. Handle the
   interleaving parameter `m`: does the bound survive interleaving (use the repo's
   interleaving stability lemmas and `_FBGrandLDBox.lean`'s `m`-independent Johnson floor)?
2. Compare with the in-repo list brackets (`GrandChallengeLDThreshold{,Elias,JohnsonSq,HalfDist}.lean`,
   `full-prize-review.md` list tables). State exactly what improves, conditional on the paper.
3. Formalize the consumer: a Lean theorem taking the paper's list bound as an explicit
   hypothesis and producing the lattice-threshold statement at production parameters.
4. From 2612.18372 take the *additive-polarization Schwartz–Zippel* mechanism and from
   2612.01276 the removal of the `q ≥ n-k-1` restriction: test whether either gives a
   non-vanishing statement for the determinants that appear in the repo's rank criteria on
   the **structured** point set `μ_n` (the repo's exact thresholds are ranks of linear
   systems on the evaluation points — see `RankReview.lean` and
   `support-rank-thresholds.tex`).
5. Then creative alternatives for (B): anything giving list bounds beyond Johnson for the
   specific subgroup domain.
