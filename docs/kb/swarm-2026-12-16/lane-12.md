# Lane 12 — Power maps, differential spectra, Dickson polynomials, Frobenius collisions

Branch: `claude/pp1216-l12-power-maps-spectra`. Report: `docs/kb/swarm-2026-12-16/reports/lane-12.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2611.26174 (exact differential spectra of five power-function families via
factorial moments and intersections of injective images); 2611.31199 (differentially
3-uniform power maps over `F_{p²}`, `F_{p³}`); 2612.21297 (permutation Dickson polynomials
of the second kind over prime fields — proof of the Qu–Ding conjecture); 2607.09669
(inverse functional identities, `F_q^×`-weight decomposition, Frobenius collision
obstructions); 2610.08012 (cyclic triorthogonal codes: a sumset condition on the spectral
support); 2611.29718.

**Idea.** The subgroup `μ_n` is the image of the power map `x ↦ x^{(p-1)/n}`; collision
counts `#{x : (x+a)^d - x^d = b}` are differential-spectrum entries, and the repo's
`uniformSylvester` / resultant non-vanishing and `PhiWindowInjective g (2^30)` (the single
hypothesis left by `_G139ArithmeticCertificate.lean`) are injectivity/collision statements
for such maps.

**Do:**
1. Read `_G139ArithmeticCertificate.lean` and the G139 `Phi` contract notes. Express
   `PhiWindowInjective` as a differential-spectrum / value-set statement and test whether
   the exact-spectrum toolkit (factorial moments, spectrum-preserving exponent changes,
   intersections of injective images) decides it for the certified prime
   `P = 2^30·(2^128+263)+1`. This is a single concrete open hypothesis at production.
2. Dickson/Chebyshev structure: `μ_n` with `n = 2^s` is the Chebyshev tower. The Dickson
   permutation criterion (`mod p-1` and `mod p+1` conditions) is a template for exact
   collision classification along the tower; apply to the repo's order-`2^s` spectra
   (`_G330SpectrumExactBoundary.lean` is the order-eight case; extend to order 16, 32).
3. Triorthogonality as a sumset condition on spectral support: the same shape as the
   repo's Schur/triple-product conditions for the syzygy strip. Check for a usable identity.
4. Then creative alternatives: exact collision classification for the prize primes.
