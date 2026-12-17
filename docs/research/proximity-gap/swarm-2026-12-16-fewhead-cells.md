# Swarm lane 08 (fewhead-cells): running log

Lane goal: the P1 rate-1/4 three-head root score S and the P2 rate-1/8 pencil/quartet statements,
both instances of the cubic benefit bound (CBB). Evidence labels: [L] Lean, [P] written proof,
[C] computation, [H] heuristic. Nothing in this log is a closure of a prize statement, and
everything below is over C unless stated.

## State (2026-12-17)

**New tool: the circle walk** ([note](fewhead-circle-walk.md), probes in
`scripts/probes/fewhead_circle_walk/`). For a three-fibre configuration realised over C, the
reality lemma lets one take the map with coefficients in Q(zeta_n) and real on the unit circle;
every Galois conjugate is then a real-analytic map S^1 -> RP^1. Reading the grid labels in the
order of each conjugate gives a cyclic word that must be accepted by an explicit finite automaton
(Rolle turns cost critical points, crossings follow the cyclic order 0 -> 1 -> oo, winding
d == m mod 2, reflection-pair parities). [P] The condition uses the archimedean place, so it is
false over F_p by design and escapes the meta-argument against abc / Mason-Stothers / Wronskian
routes.

- Not sharp alone: on mu_16 it admits r = 14 at m = 5 and r = 16 at m = 6 (true maxima 12 and
  15), even together with the twist inequality. [C]
- Used as a filter it gives a complete exact method: SAT-enumerate the walk-feasible labellings
  (DFA encoding, affine normalisation 0, 2^s in A), decide each by its rank modulo
  p = 2013265921, and block every labelling that agrees on a full-rank row basis (2m+2 sites),
  with all affine images (justified by rank over Q(zeta_n)). [C]

- Sign form [P]: with no extras, e_i (-1)^{R(i)} is constant over the letter changes of every
  Galois-order word (R(i) = repeats so far); each extra repairs at most two sign changes.
- Exact so far [C]: mu_16 enumerations reproduce the cubic and exclude 25 walk-feasible (5,5,4)
  orbits by rank. On mu_32 the walk alone excludes the full profiles (5,5,5), (7,7,7), (9,9,9),
  (10,10,10) at every normalisation and accepts (3,3,3), (6,6,6), (8,8,8): it reproduces the
  full-fibre classification there with no arithmetic input. (7,7,6) on mu_32 is walk-infeasible
  at s=1,2; at s=0 walk-feasible labellings exist and every one found so far has nullity 0 mod p.
- Explanation [P + C]: for two full fibres the walk's parity content is total positivity of a real
  cyclotomic unit; the units have full signature rank for all n <= 2048 (`signature_rank.py`),
  so it equals the mod-2 reduction of the survey's exact cyclotomic linearisation. The walk adds
  information only for partial fibres.
- mu_64 full profiles (5..15, s=0) were started and have not finished a single s=0 branch in about
  40 minutes; this confirms that SAT does not scale to mu_64 in this form.

Open target: the four open profiles of the cubic benefit report at mu_64, (14,13,13) at degree 14
and (15,14,12), (15,13,13), (14,14,13) at exact degree 15. Excluding them settles the rate-1/4
MCA form of CBB at n0 = 64 over C (T(64,14) and its quotient form). SAT enumeration costs about a
minute per walk-feasible labelling already on mu_32 at s = 0, so this needs a dedicated search
(next step: depth-first search with segment pruning from the sign form plus incremental rank
pruning modulo p).

## What died and why (do not repeat)

- An earlier worker's sign-change (parity) condition (`~/w08/rolle_sat.py` on the lane box) is
  implied by the circle walk and strictly weaker: its (7,7,6) labelling on mu_32,
  `A.AB.BC..CB.BB.AA.AC..CA.AB.BC.C`, fails the walk at units 1, 7, 9, 15.
- Forward-only NFA CNF encodings and CP-SAT automaton constraints are far too slow (hours at
  mu_32 degree 7); the determinised, minimised DFA with exactly-one state variables is 30x faster.
- The walk plus the twist inequality is still not sharp on mu_16 above n/4; the arithmetic must
  come from the rank test, not from more topology.

## For other lanes
