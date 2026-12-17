# The six lane-14 HDX / expander / rigidity arXiv ids — body relevance triage

**Date:** 2026-12-17. **Evidence:** [abstract] (arXiv abstract pages fetched on the box; bodies not
read). Closes the one open item of lane-14 deliverable (1). Verdict up front: **none of the six
touches Reed-Solomon list-decoding or mutual correlated agreement on a smooth multiplicative coset
`μ_n`, and none moves a window endpoint at `n = 2^30`, `|F| < 2^256`, budget `2^128`.** This matches
the brief's prediction ("no HDX technique in the record touches RS on a smooth coset, so expect
nothing"). Two of them contain homonyms ("rigidity", "Paley") that must not be mistaken for the
campaign's objects; those are flagged below. Any future import from these must be reported
conditional on a body read.

## 1. arXiv 2603.24788 — Algebraic Expander Codes (Kaufman–Ta-Shma-style; "KT26") [2026-03-25]

Tanner codes whose local constraints are Reed-Solomon, evaluated on an orbit of a non-commutative
subgroup of `AGL(1,F)` (translations + scalings); the sparse coset geometry is a spectral expander
proved by additive character sums. Goal: constant global rate bounded away from 0 even in the
low-local-rate regime `r ≤ 1/2`, with constant relative distance. **Why it does not apply:** this is
a *construction* of asymptotically good codes on an **affine-group** orbit, not list-decoding of RS
on the **multiplicative** subgroup `μ_n`, and it states no list-size or MCA bound. The RS-locality +
Schur-product (multiplication) property is of background interest to proximity-testing frameworks,
but moves no list or MCA endpoint. Parent of the quantum paper (2606.22472).

## 2. arXiv 2612.16305 — Good Multiplicative LTCs from Coset Complexes over Matrix Algebras [2026-12-10]

Constant rate/distance/soundness/locality LTCs on simplicial HDXs (Dinur–Liu–Zhang), built on a
Kaufman–Oppenheim coset complex over a matrix algebra with lifted RS local codes; yields triples
`(C_1,C_2,C_3)` with a transitive group action and the multiplication property
`C_1 ∘ C_2 ⊆ C_3` (`C_i` high-degree polynomial codes). **Why it does not apply:** HDX/coset-complex
LTCs with the Schur-product property are a genuinely multiplicative-friendly code family, but the
code is a tensor/polynomial code on an HDX, **not** RS on `μ_n`; there is no beyond-Johnson
list-size statement and no MCA quantity. The multiplication property is exactly the primitive a
proximity-testing protocol wants, so this is the most "adjacent" of the six — but it bears on how one
would *build a protocol*, not on closing a list/MCA window for the sponsor's RS instance.

## 3. arXiv 2606.22472 — Quantum Codes with Transversal CCZ Gates [2026-06-21]

Asymmetric quantum CSS codes with transversal `CCZ` from the algebraic expander codes of (1), via a
refined algebraic-puncturing theorem (Golowich–Guruswami framework). **Why it does not apply:**
quantum error correction; no classical RS list-decoding / MCA content. Irrelevant to every window.

## 4. arXiv 2612.18599 — CharRigid: Explicit Superlogarithmic Matrix Rigidity over Finite Fields [2026-12-06]

Explicit **matrix rigidity** lower bounds over fixed finite fields (Cauchy–Trace matrices over
prime-power fields; prime-field residue circulants; strongly-explicit binary **Paley** matrices),
beating classical minor bounds by a log factor. **Homonym warning — this is NOT the campaign's
"rigidity."** Matrix rigidity = the minimum number of entries to change to drop a matrix's rank (a
circuit-complexity notion). The lane-02/Step-B "rigidity below the norm band" is about the structure
of RS agreement configurations, an unrelated object; and the "Paley matrix" here is a rigidity
construction, **not** the lane-12 Paley / geometric-progression agreement structure. There is no
pathway from matrix-rigidity rank lower bounds to an RS list-size or MCA bound on `μ_n`. Flag for
lanes 02 and 12 so the homonym is not chased.

## 5. arXiv 2612.22155 — Subspace Recovery and Inapproximability of Parameterized k-Clique [2026-12-14]

W[1]-hardness of approximating `k`-Clique, via a finite-geometric subspace-recovery conjecture
resolved with a **Frobenius code** — "a sparse, Frobenius-twisted variant of Reed-Solomon codes" that
assigns a distinct Frobenius automorphism to each column so a collision between polynomial
evaluations isolates a prescribed coordinate. **Why it does not apply:** the objective is
coordinate-isolation / subspace recovery for a hardness reduction, not bounding the number of RS
codewords close to a received word; the Frobenius-twisted RS is a different code with a different
goal and carries no list-size-vs-agreement statement for `μ_n`. The per-column Frobenius twist is a
novel RS variant worth noting as technique, but it moves no endpoint.

## 6. arXiv 2612.00841 — Fifth-Power Lower Bounds for Products of Bounded-Degree Polynomials over Prime Fields [2026-12-01]

Lower bounds `L_d^{(p,q)}(n) = Ω(n^5 / polylog)` on the occurrence-cost of representing the signed
modular predicate `F_{q,n}: {−1,1}^n → {−1,1}` as a product of functions of bounded functional degree
over `F_p` (quartic-factor fifth-power argument; char-3 refinement; four-shadow counting for degree
`≥ 4`). **Why it does not apply:** this is a Boolean-function / polynomial-complexity **lower bound**
on representation cost; its object (a modular predicate over the Boolean cube) is not an RS agreement
count, and it yields no list-size or MCA statement. The only faint resonance is methodological — the
shadow-counting / fixed-degree-product lower-bound machinery against low-degree-polynomial products
over `F_p` is the same genre as the campaign's cubic/quartic "benefit bound" (lanes 07/08), so it is
worth a glance there *as a lower-bound technique*, but the quantities are different and nothing
transfers directly.

## Net

Deliverable (1) open item closed. None of the six is a source for the Step-A rigidity input to the
RS list inverse theorem, nor for any list/MCA window endpoint. The two adjacent items are the
multiplicative-friendly coset/HDX codes (1, 2) — relevant to building a proximity-testing protocol,
not to the sponsor's list/MCA windows on `μ_n` — and the lower-bound genre of (6) for lanes 07/08.
Homonym traps: (4) "matrix rigidity" ≠ Step-B rigidity; (4) "Paley matrix" ≠ lane-12 Paley.
