# Lane 01 — Hidden-derivative MCA at capacity (Jeronimo, arXiv 2609.05870) — MCA half

Branch: `claude/pp1216-l01-hidden-derivative-mca`. Report: `docs/kb/swarm-2026-12-16/reports/lane-01.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Paper:** 2609.05870, *Algorithmic List Decoding at Capacity and Optimal Proximity Gaps for
Reed–Solomon Codes*. Claim: for ordinary RS over prime fields on **arbitrary prescribed
evaluation sets** (so smooth domains are included), for lines the MCA error is
`n^{O_γ(1)}/q` at radius `1 - k/n - γ` with no proximity loss; for degree-`ℓ` curves at
most `n^{O_{γ,ℓ}(1)}` bad parameters.

**Why it could decide target (A).** At `n = 2^30`, `q < 2^256`, tolerance `2^-128`, a
bound `n^C/q ≤ 2^-128` needs `C ≤ (log2 q - 128)/30`, i.e. `C ≲ 4.26`. Everything turns on
the **explicit exponent** `C(γ, rate)` hidden in `O_γ(1)`.

**Do:**
1. Read the full proof. Extract every exponent and constant explicitly: the hidden-derivative
   order, the interpolation degree budget, the cover by constant-dimensional varieties and
   its cumulative degree, the count of excluded parameter values. Produce the explicit
   function `C(γ, ρ)` (or the best you can certify) and the largest radius `1-ρ-γ` at which
   `n^C/q ≤ 2^-128` holds at the repo's two designated `2^30` primes and for all
   `P_BLS ≤ p < 2^256`. Compare with the current lower endpoints in
   `full-prize-review.md`. Even one more certified error is progress; a certified exponent
   table is a deliverable in itself.
2. Check the hypotheses against production: prime field, `q ≥ n`, "sufficiently large `n`"
   (how large? is `2^30` inside?), "exact agreement support not a maximal jointly explained
   support" versus the repo's `mcaEvent` definition, attained-maximum versus supremum.
   Write the precise translation or the precise mismatch.
3. Reconcile with the in-repo **upper** endpoints (first failure at most 520,093,677 at rate
   1/2 etc.) and the breakdown constructions (`CS25Breakdown*`, the upper-bound-construction
   notes). The paper's bound and those constructions must be consistent; find where the
   polynomial factor absorbs them, or find the contradiction.
4. The repo already has a hidden-derivative arc
   (`docs/kb/deltastar-hd1-hidden-derivative-interpolation-2026-09-05.md`,
   `deltastar-hdd-cap-design-2026-09-06.md`, `mca-fixed-scalar-tangents.md`,
   `mca-prolonged-jets.md`, `mca-derivative-products.md`, `mca-quotient.md`). Identify the
   **one new ingredient** of the paper that this arc lacks (the specialization-safe
   differential equation and its variety cover are candidates) and port it: first as a
   written argument with explicit numbers at `2^30`, then in Lean.
5. Hunt for an error in the paper with the same energy as for a use of it. A located gap,
   with the counterexample or the failing step, is also a result.
