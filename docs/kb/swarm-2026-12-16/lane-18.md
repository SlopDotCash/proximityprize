# Lane 18 — Creative: higher-order MDS / agreement hypergraphs at roots of unity

Branch: `claude/pp1216-l18-hypergraph-mds-roots-of-unity`. Report: `docs/kb/swarm-2026-12-16/reports/lane-18.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

A **creative-alternatives** lane aimed at target (B) and at the rate-1/2 strip. Establish
novelty by `grep` before each step and record what you found.

## The idea

The capacity results for Reed–Solomon list decoding with *generic* evaluation points
(Brakensiek–Gopi–Makam arXiv 2206.05256; Guo–Zhang 2304.01403; Alrabiah–Guruswami–Li
2304.09445) rest on one equivalence: an RS code is average-radius list decodable up to
`(L/(L+1))(1-R)` with list size `L` **iff** it is MDS(L+1), **iff** the *reduced
intersection matrix* of every agreement hypergraph with the weak-partition-connectivity
property is nonsingular. For generic points nonsingularity is the GM-MDS theorem. For the
smooth domain `μ_n` each such determinant is an explicit polynomial evaluated at roots of
unity, so a singular configuration is a **torsion point** on a determinantal hypersurface.

At rate 1/2 and `L = 2` the radius is `1/3` — the value the repo's SYZ arc conjectures for
`δ*` there (`357913941/2^30`, see `docs/research/proximity-gap/AGENTS.md`, "rate-1/2 strip
route"). So "how far is RS on `μ_n` from MDS(3)" is the strip question in another
language, and the three-codeword reduced intersection matrix should be the repo's
generalized Sylvester / Hilbert–Burch object (`uniformSylvester`, `ι ≤ 1`).

Papers from the user's list that belong here: 2612.07795 (explicit MDS(3) RS in dimension
three from points of a conic — a **multiplicative group** of order `q ± 1` — plus the
lower bound `q ≥ n² - 7n + 11` and the 2-dimensional-subspace bound); 2612.18372 (a
Schwartz–Zippel lemma on a structured, exponentially thin point set, by additive
polarization); 2612.22790 (inverse theorem: small Schur square forces RS structure).

## Do

1. Dictionary first. Write the exact correspondence between the reduced intersection
   matrix for three codewords and the SYZ objects (`_SYZ40FinalAssembly.lean`,
   `_SYZ46CensusBridge.lean`, SYZ38/39 generalized Sylvester, SYZ49, SYZ61–65, SYZ70/71).
   If the repo already has this dictionary, cite it and go to step 2. State which known
   theorems of the hypergraph literature become statements about the SYZ hypotheses.
2. 2612.07795 gives a group-structured point set that **is** MDS(3). Find exactly which
   property of the conic torus makes the concurrency condition fail to occur, and test the
   same argument on `μ_n ⊂ F_p` and on the norm-one group containing `μ_n` when
   `n | p + 1`: where does it break, and what is the resulting exact MDS(3) defect
   (which concurrent-secant patterns occur, how many)? Exact probes with a `p`-sweep.
3. Torsion classification in small cases: for dimensions and list sizes small enough to
   compute symbolically, find all torsion cosets in the determinant loci and check them
   against the repo's exact small tables (dimension-two thresholds at lengths 16 and 32,
   the six-hit census, `full-prize-review.md`). Then ask what the pattern says at constant
   rate, which is what the prize needs; do not report a fixed-dimension result as a
   constant-rate one.
4. The GM-MDS proofs are inductions on the hypergraph ("generic zero patterns"). Identify
   the single step that uses genericity and test whether roots of unity satisfy it outside
   an explicit, countable family of exceptions. A proof that the exceptions are exactly
   the known structured (coset) configurations in some range would be a real result.
5. Formalize what survives; log refuted routes with the obstruction.
