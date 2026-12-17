# Lane 10 — Monodromy, homological stability, maximal estimates: routes to square-root cancellation

Branch: `claude/pp1216-l10-monodromy-sqrt-cancellation`. Report: `docs/kb/swarm-2026-12-16/reports/lane-10.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2612.16798 (Hooley's R* beyond Pólya–Vinogradov: dipole energy, `SL_4`
monodromy, direct moment estimates, conditional square-root cancellation for short twisted
Kloosterman sums); 2504.00363 (square-root cancellation for hyperplane averages
characterizes finite fields among finite rings); 2606.26440 (optimal homological vanishing
lines ⇒ cancellation of character sums over `F_q[t]`); 2609.33829 and 2611.26738
(square-root cancellation in hyperbolic counting via maximal estimates); 2612.24799.

**Target (C).** The missing certificate is signed/correlated control of a cross-arc
functional of `μ_n` at square-root scale; unsigned sup-arc shapes are refuted (G90) and
chaining is closed (G70, G94).

**Do:**
1. 2612.16798: "dipole energy" and *direct moment estimates* with monodromy input are a
   template for bounding a max by moments of a family with large monodromy. Formulate the
   family whose trace function is the Gauss-period / incomplete character sum of `μ_n`
   (Kummer cover `x ↦ x^{(p-1)/n}`); compute what Katz-type equidistribution would give
   and where it fails (the conductor is `(p-1)/n`, huge — quantify exactly). Determine if
   the dipole-energy device circumvents the conductor loss.
2. 2606.26440: function-field analogue. State the `F_q[t]` analogue of the wall (subgroup of
   `(F_q[t]/P)^×` of smooth order) and test whether a vanishing line of braid-group homology
   gives the analogue. A proved function-field analogue is a legitimate result; say plainly
   that it is not the production statement.
3. Maximal-estimate routes (2609.33829, 2611.26738): replace sup over dilates by a maximal
   function bound; check against the repo's refutation of unsigned sup-arc certificates —
   a maximal estimate with a *signed* kernel is not covered by G90.
4. 2504.00363: the Hart–Iosevich–Koh–Rudnev mechanism; note what a subgroup-restricted
   version would say.
5. Then creative alternatives from arithmetic geometry (ℓ-adic, Deligne–Katz, Kowalski–Michel
   sheaf-theoretic bilinear forms) with explicit conductor bookkeeping at prize shape.
