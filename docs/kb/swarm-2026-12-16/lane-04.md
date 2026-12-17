# Lane 04 — Curve decoding, LCL equivalences, folding, and Galois-ring lifting

Branch: `claude/pp1216-l04-curve-decoding-folding`. Report: `docs/kb/swarm-2026-12-16/reports/lane-04.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2610.38862 (Goyal–Guruswami–Sun: improved LCL equivalences, curve-decoding
alphabet sizes; every known subspace-design construction has the RLC threshold);
2612.20259 (ListFold: MCA up to Johnson for candidates passing three random evaluations);
2511.04135 (list decoding RS/FRS over Galois rings by successive lifting and a congruence tree).

**Do:**
1. 2610.38862: curve decodability is a row-span-constrained LCL property implying PG/CA/MCA.
   The results are for random or subspace-design codes. Determine exactly which property of
   the code is consumed and test whether smooth RS on `μ_n` has it or provably lacks it
   (the repo's `_W17CurveDecodStitching.lean`, `GG25CurveDecodabilityB2Capstone.lean`,
   `_ZW17RecursivePeeling.lean` are the in-tree consumers). Extract the *rank-sensitive
   counting* argument and try it on the repo's rank criteria.
2. 2612.20259: the "three random evaluations before folding" device removes candidates.
   The prize statement has no such evaluations, but the proof technique (how out-of-domain
   evaluations cut the bad set to Johnson) may transfer to the repo's fixed-scalar-tangent
   and prolonged-jet equations. Try it.
3. 2511.04135: lifting from the residue field with a per-step candidate bound. Test the
   converse direction: lift the prime-field problem to `Z/p^a` or a Galois ring / to
   characteristic zero where the subgroup becomes genuine roots of unity, bound there, and
   reduce. The repo has characteristic-transfer no-gos; check them first.
4. Then creative alternatives in the curve-decoding theme.
