STATUS: EXHAUSTED

Lane 14 (expanders / rigidity / HDX), branch `claude/pp1216-l14-expanders-rigidity-hdx`.
No target (A), (B) or (C) moved. One axiom-clean Lean leaf of exact identities and two
reproducible probes; everything else is a recorded negative with its obstruction.

**Not pushed.** `git push` to `https://github.com/SlopDotCash/proximityprize.git` returns 403
from this box ("Permission ... denied to lalalune"), with and without `gh` as credential
helper. Commits `968186b997`, `4a9274ebdd`, `fc6c585376` and the one adding this report exist
only in `/home/user/pp-papers` on `bx_mktnpstf` and in the git bundle the worker copied to the
integrator's scratchpad.

Depth caveat: this was one pass. Items marked "analysis only" below have no probe or Lean
behind them.

## Artifacts

| Artifact | What it establishes | Kind |
|---|---|---|
| `ArkLib/Research/ProximityGap/Frontier/_S16L14KTCosetGraphAbelian.lean` | Exact identities for the Kopparty–Tamo two-step walk over any finite field (below). | Lean, unconditional, `#print axioms` = `[propext, Classical.choice, Quot.sound]` for all five headline theorems |
| `scripts/probes/s16_l14_kt_coset_graph.py` (+ `_out_…txt`) | K–T equation (13) and Theorem 4.8 at three toy instances of the paper's own construction; prime-field analogue; trace identity; p-sweep `n ∈ {16,32,64}`, `p` from `n²` to `n⁴`. | probe (numpy, float eigenvalues, exact integer relation counts) |
| `scripts/probes/s16_l14_links_and_exponents.py` (+ `_out_…txt`) | Vertex links of the clique complex of `Cay(F_p, μ_n·{1..L})` are disconnected past the collapse scale; integer versus real depth in the Wick model bound at `n = 2^30`. | probe (standard library, exact) |

Lean theorems (namespace `ArkLib.ProximityGap.Frontier.S16L14KTCosetGraphAbelian`; `T` =
translation set, `H` = scaling set, `eta` = the in-tree Gauss period):

- `ktWalk_addChar`: `∑_{g∈T} ∑_{h∈H} ψ(a(s + h⁻¹g)) = ktEigen ψ T H a · ψ(a s)` with
  `ktEigen = ∑_{g∈T} eta ψ H⁻¹ (a g)`. Every additive character is an eigenfunction.
- `ktEigen_pair`, `pair_gap_iff_period_bound`: for `T = {0,1}` the eigenvalue is
  `|H| + η_a`; a bound on the nontrivial spectrum of the two-point walk is equivalent, with
  no loss, to the same bound on the Gauss periods. `eta_eq_ktEigen_insert_sub`: adding one
  translation adds one period.
- `norm_ktEigen_le`: general form of K–T Proposition 3.3.
- `sum_ktEigen_pow`, `sum_card_add_eta_pow`: `∑_a ktEigen(a)^k = q · #{(g_i,h_i)_{i<k} :
  ∑ h_i⁻¹ g_i = 0}`. The trace method on this graph is an additive-relation count.

None of these bounds a Gauss period.

## Per-paper table

| Paper | Mechanism | In-repo object | What was tried | Outcome |
|---|---|---|---|---|
| 2603.24788 Kopparty–Tamo | Coset graph of `A = S ⋊ H`, `G` an additive `F_p`-subspace, `H` a multiplicative subgroup. `σ₂² = max_a Pr_h[h⁻¹a ∈ G^⊥] ≤ 1/p + M/|H|`, `M = max |∑_{h∈H} χ_a(h)|`. | `eta`, target (C) | Read Section 3, Theorem 4.8, Lemma 5.7, Theorem 5.8 and re-derived (12)→(13) and Prop. 3.3; checked (13) and Thm 4.8 numerically over `GF(2^6)`, `GF(3^6)`, `GF(2^12)`; formalized the general identities. Rate, distance and decoding claims not checked. | **Nothing to import.** They prove `M` in two cases only: `H = F_{p^m}^×` (subfield, orthogonality, `M = 1`) and `H` of constant index `1/γ` in `F_q^×` (Gauss sums, `M ≤ √q`, useful only for `|H| > √q`). The thin range is avoided by construction. Over a prime field `G` must be `0` or `F_p`, so the construction itself degenerates. Commits `968186b997`, `4a9274ebdd`. |
| same, converse | Prove expansion without Fourier analysis, deduce a period bound. | A8 entry of `DISPROOF_LOG.md` (affine group), G80Y/G80Z arc equivalence, G99 | Lean identities above; probe part B/C. | **Circular.** The operator is a convolution on the additive group, so the non-commutative group adds sparsity, not spectrum. Trace method = relation count = the moment ladder (binomial transform for `T = {0,1}`). With an interval `T = {0..L-1}` the eigenvalue is a Dirichlet-kernel average of periods, i.e. occupancy of the dilate in an arc of length about `p/L`; in the probe `σ₂²` falls to about `2/n` at `L ≥ 4√p` for `n = 32, 64` while `M/n` is between 0.30 and 0.72 at those toy sizes, so expansion at large `L` does not see `M`. Only `L = 2` is equivalent to the period bound. |
| 2606.22472 Elishco–Tamo | Puncturing K–T codes for transversal CCZ. | none | Keyword skim only. | No character-sum content beyond K–T. Not read in full. |
| 2612.16305 Li | DLZ-style local-to-global: agreement-testable local tensor codes plus link expansion `λ·κ ≤ c₀δ`, local correction. | MCA soundness, FRI fold tower | Read the statements and proof outline of Section 5 (Prop. 5.1, 5.4, Lemmas 5.9–5.11). Proofs not verified. Analysis only. | **No transfer.** (i) The conclusion is `dist ≤ poly(s)·ε` for small rejection probability, a unique-decoding-regime statement; all four production brackets start above Johnson. (ii) It needs connected expanding links; in the fold tower the incidence between `μ_n` and `μ_{n/2}` is a disjoint union of 2-stars (second eigenvalue 1). (iii) An MDS code has no constraint on fewer than `k+1` coordinates, so plain RS has no local views to test. Agreement tests see only overlaps of agreement sets, which the no-go filter (first row) already caps at Johnson. |
| 2612.18599 CharRigid | `|E⟨q_α,p_α⟩|^{2s} ≤ D · max_γ E_β |⟨p_γ,p_β⟩|^s` with real `s` chosen so that `u^s` equals the diagonal mass, where `u` is a pointwise Weil bound for complete sums. | Wick ladder, Paley face | Read Section 3 and Lemma A.1 with the exponent choice; rigidity theorems not verified. Probe part M. | **No transfer.** The real exponent is free there because the off-diagonal terms are bounded pointwise by complete-sum Weil bounds; nothing is counted. In the Wick ladder the moment is a count, and for thin `μ_n` the pointwise bound is the open statement. Replacing integer by real depth in the Wick model bound changes it by at most `2.6·10⁻⁶` relatively at `n = 2^30`, `p = 2^158…2^256` (optimal depth 110–178). Integrality of the depth is not where the loss is. For Paley sums the inequality is the classical Hölder-plus-complete-Weil bound, nontrivial only when one set exceeds `√p`. |
| 2612.22155 | "Frobenius code": Galois-twisted RS columns isolate basis vectors in sums of two subspaces. | none | Read the proof outline of Theorem 1.3. Not verified. | No transfer: a covering construction over binary extension fields of composite degree; nothing about agreement or lists for a fixed RS code. |
| 2612.00841 | Lower bounds for products of bounded-degree polynomials representing a modular predicate. | none | Abstract and keyword skim only. | No mechanism identified. The paper calls its own bounds "candidate" estimates. |

## Refuted routes and obstructions

1. **Expansion of the K–T coset graph as a non-Fourier certificate for (C).** Obstruction:
   `ktWalk_addChar` + `pair_gap_iff_period_bound` (spectrum is additive Fourier; sparsest case
   is the period bound itself) and `sum_ktEigen_pow` (trace method is the relation count).
   The semidirect-product zig-zag theorem of Alon–Lubotzky–Wigderson takes expansion of the
   orbit Cayley graph on the normal factor as a hypothesis, which here is the period bound
   (recalled from the literature, not re-derived).
2. **Short-arc non-Fourier bounds feeding K–T expansion** (analysis only). From
   `|D_L(x)| ≤ min(L, p/(2|x|))`, if at most `m` points of any dilate lie in `|x| ≤ V` then
   `|ktEigen|/(nL) ≤ m/n + p/(2VL)`. With G99 (`m ≤ n-1`, `V < √(p/2)`) this is below 1 only
   for `L > n√(p/2)`, where the degree `nL` is at least `p/√2` when `p ≤ n⁴`. Vacuous at prize
   shape.
3. **Trickling-down on the clique complex of `Cay(F_p, μ_n·{1..L})`.** Probe part T: for
   `n = 32` the link of a vertex has `n` isolated vertices for `L = 1`, exactly `n/2`
   components for `L = 2` at every tested prime, and `n/2` components for `L = 4` at the three
   tested primes with `p ≥ n^{3.5}` (only the characteristic-zero relation `h - (-h) = 2h`
   joins rays). Connected links at `p = 1153, 5857, 32801` (`n = 32`, `L = 4`), at `p = 4129`
   and at the Fermat prime `65537` (`n = 16`) are small-field or `2 ∈ μ_n` artifacts. The
   sweep is short (`n ≤ 32`, `p ≤ n⁵`). Link eigenvalue 1, so
   the theorem gives nothing.
4. **Rigidity lower bounds as a lower endpoint for MCA** (analysis only). MCA failure at
   radius `e` gives codeword rows `c_j = u_0 + γ_j u_1 + e_j` with `|supp e_j| ≤ e`. For three
   bad `γ` the combination `∑ λ_j c_j = ∑ λ_j e_j` (with `∑λ_j = ∑λ_jγ_j = 0`) is a codeword of
   weight at most `3e`, so for `3e < n-k+1` the rows are collinear and the number of bad `γ`
   is at most `2e+2`. This is the minimum-distance (untouched-minor) argument and it stops at
   `(1-ρ)/3`: 0.167 at rate 1/2 against a bracket starting at 0.3209. At constant rank,
   "rigidity of the evaluation matrix" is a restatement of MCA; the known explicit rigidity
   bounds live at rank `n^{Ω(1)}` and say nothing here.
5. **Continuous moment exponents.** See the CharRigid row.

## Open leads, ranked

1. (low) In an extension field the K–T formula is a subspace-incidence count,
   `σ₂² = max_a |aH⁻¹ ∩ G^⊥|/|H|`. If any production field is `F_{p^k}` with small `p`, the
   period bound becomes a statement about a multiplicative coset meeting an `F_p`-subspace,
   which is a polynomial-gcd count rather than a character sum. Irrelevant for prime fields,
   and subfield counterexamples (no-go A17) apply.
2. (low) Intermediate translation sets: `ktEigen` for `T = {0..L-1}` with `2 < L < √p` is a
   signed prefix sum of periods along `a, 2a, …`; this is the same object as the in-tree
   prefix-deviation reduction (G97/G80Z), so no new handle was found.
3. Nothing in this lane's papers bears on (A) or (B).
