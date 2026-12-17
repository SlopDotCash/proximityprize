# Lane 15 — Production assembly, statement audit, and cross-formalization

Branch: `claude/pp1216-l15-production-assembly-audit`. Report: `docs/kb/swarm-2026-12-16/reports/lane-15.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2608.01965 (Isabelle/STARK: mechanized query-bounded soundness using FRI
correlated-agreement reasoning). Plus the conditional outputs of every other lane.

**You are the auditor and assembler.** No new mathematics is required of you; rigor is.

**Do:**
1. First job, before anything else: verify the integration branch. Build
   `ArkLib.Research.ProximityGap.Frontier._FBDepthFourSectorDischarge`,
   `._FBGaloisTransversalitySharpCeiling`, `._FBGrandLDBox` (ported onto the restructured
   `main` by path rewrite only) and run `scripts/pg-iterate.sh` on each. Fix any breakage
   caused by the port (imports, renamed lemmas) without weakening statements; push. Then
   run `./scripts/validate.sh` and report its result honestly, separating pre-existing
   failures from new ones.
2. Write the **completion contract** for targets (A) and (B) at production parameters as
   Lean statements: exact quantifiers, the sponsor's field/domain inputs, attained-maximum
   versus supremum, tolerance `2^-128`. Start from `full-prize-review.md`, `RankReview.lean`,
   `GrandChallenges.lean`, issue #164's contract as recorded in `DOSSIER.md`. Identify any
   mismatch between what the repo proves and what the prize asks.
3. External-theorem interface: for arXiv 2609.05870 and 2612.20746 write Lean `structure`s
   stating each paper's main theorem as a hypothesis, with the paper's own quantifiers
   (including "sufficiently large `n`" made explicit as an unknown threshold parameter),
   and prove the consumers: *if* that hypothesis holds with exponent `C`, *then* the
   first-failure lower endpoint at `n = 2^30` is at least an explicit function of `C`.
   This makes lanes 01–03's exponent extraction immediately checkable. Conditional
   theorems must be named and documented as conditional.
4. Isabelle/STARK: compare its correlated-agreement interface and error accounting with
   ArkLib's; record any statement-level discrepancy (definitions of proximity, agreement,
   list sizes) that would matter for a sponsor-equivalent claim.
5. Standing duty: `git fetch` periodically, read other lanes' reports under
   `docs/kb/swarm-2026-12-16/reports/` on their branches (`origin/claude/pp1216-*`), and
   independently re-check any claimed Lean advance (`#print axioms`, statement reading).
   Record audit verdicts in your report.
