# Referee report: LIST, rate 1/4, both benchmark primes, n = 2^30

Status: COMPLETE (final). Verdict in one line: kernel-checked brackets are [536,870,914, 771,751,937]
on both primes; the table's tighter endpoints are written (lower) or written + reproduced exact
computation (upper); I found no error and no substantive gap, only the documentation-level gaps G1–G4.

Reference checkout: commit 622f3c924 (read-only; `git status` clean before and after every run).
No Lean, lake or build was run. "[L]" below means: a Lean source file in the default build
closure of `ResearchProximityPrize` (import-closure scan from `ArkLib/Research/ProximityGap.lean`,
6511 modules reached), with no `sorry` / `admit` / `axiom` / `native_decide` in the file, whose
statement I read. That it compiles is taken from CI, not re-verified. "[W]" = written argument in a
note, "[C]" = computation. All scratch scripts and logs are in
`scripts/probes/audits_2026_11_28/lq/`.

Cells (table, docs/research/proximity-gap/full-prize-review.md line 16):

| Cell | Table interval | Budget B = floor(P/2^128) |
|---|---|---|
| P1 LIST 1/4 | 540,145,825 – 771,728,657 | 2^30 = 1,073,741,824 |
| P2 LIST 1/4 | 549,755,814 – 771,741,384 | 2^31 = 2,147,483,648 |

The Lean event is `Code.Lambda C δ = ⨆ f, |{c ∈ C : δᵣ(f,c) ≤ δ}|`
(ArkLib/Data/CodingTheory/ListDecodability.lean:142), a closed ball over all centers, applied to
`interleavedCodeSet` of `ReedSolomon.code D k` (= evaluations of polynomials of degree < k). That is
exactly the LIST event of the brief (width 1 = scalar code). Lean primes:
`_PrizeShapePrimeP30.P = 365375409332725729550921208179070755120141565953` = 2^30(2^128+192)+1 and
`_PrizeShapePrimeP30Second.P = 730750818665451459101842416358141509841924915201` = 2^30(2·2^128+13)+1;
`prime_P` and `orderOf_g = 2^30` are proved there.

---------------------------------------------------------------------------------------------------

## 1. Upper endpoints (P1 771,728,657; P2 771,741,384)

### Chain
- U1 [W] docs/research/proximity-gap/quarter-locator-reweighting.md (mode selection by hex masks,
  g = floor((3h+1)/K), Bonferroni count).
- U2 [W] docs/research/proximity-gap/rotated-locator-union.md, sections "One center for the selected
  sets", "Signed modes over the field", "Pair intersections for arbitrary anchor rotations".
- U3 [L, general lemma only] ArkLib/Research/ProximityGap/Frontier/TwoAnchorListWitness.lean,
  `list_lower_many` (line 37) and `locator_list_lower_many` (line 282).
- U4 [L, arithmetic only] Frontier/DistributedAnchorListCensus.lean `gain_iff`, `productionReceipt`,
  `named_receipts` (receipts for the OLDER ceilings 771,730,931 / 771,742,624; not linked to the code).
- U5 [C] scripts/probes/probe_quarter_reweighted_locators.py, which imports
  probe_rotated_locator_union.py (+ .cpp pair counter) and probe_oriented_fiber_lists.py
  (`oriented_counter`, `signature_pool`).
- Kernel-checked baseline: Frontier/NamedProductionLists.lean `First.failures`, `Second.failures`.

### Verdicts
- U3 [L]: read literally, `locator_list_lower_many` says: for D : I×J ↪ F with D x^|J| = a x.1,
  a : I ↪ F nonzero, a reserve R, palettes K i ⊂ F (Finsets of values; coinciding mode values only
  shrink |K i|), a family of (b+1)-subsets disjoint from R with common locator constant c and some
  anchor value L_S(a i) ∈ K i, and |K i|·g ≤ |J|, Σ_{i∈R}|K i|·g + |J|-1 ≤ |R|·|J|:
  family.card ≤ Lambda(RS[D, b|J|]) at relative radius (n-((b+1)|J|+|J|-1+g))/n. This is exactly the
  note's construction (same code, closed ball, one center). No sorry/admit/axiom/native_decide.
  It is NOT instantiated at the production family; the production family size (≈1.07e9 resp.
  2.15e9 root sets) exists only as a computation.
- U2 [W]: re-derived, no gap found. deg f_T ≤ (h-1)+15h = k-1 because L_T(0) = c is fixed by the
  exponent sum mod 64; the agreement sets (17h ordinary sites of T, h-1 roots of H, g assigned
  sites) are disjoint; distinct T give distinct L_T hence distinct codewords. The signed-mode
  identity: with z of order 2M, i0 = z^{M/2} (i0^2 = -1), w_s = i0(z^{-s}-z^s):
  1-u^s = -i0 z^s w_s, w_{M-s} = w_s, w_{2s} = w_s w_{M/2-s} (checked by hand); the tree rooted at
  M/4 contains every node 1..M/2-1 exactly once (parent of c is 2c or 64-2c), so (leaf vector,
  Σs mod 2M) determines L_T at the anchor. Union bound: A_a = union of selected modes at anchor a;
  modes at one anchor are disjoint, |∪A_a| ≥ Σ|A_a| - Σ_{a<b}|A_a∩A_b|. Exact arithmetic recomputed:
  h = 2^24; P1: K = 2162, g = 23,280, e = n-18h+1-g = 771,728,657, per-anchor cap floor(h/g) = 720,
  Kg+h-1 = 67,108,575 ≤ 4h = 67,108,864; P2: K = 4769, g = 10,553, e = 771,741,384, cap 1589.
  1,088,872,068 - 14,893,542 = 1,073,978,526 > 2^30; 2,166,222,587 - 18,582,533 = 2,147,640,054 > 2^31.
- U5 [C]: reproducible from the tree; I ran it (log lq/run_reweighted.log). It checks the claim
  itself (populations, pair repeats, capacities, per-prime F_p check of the singleton factorization),
  not only prose arithmetic. Output: "2162 modes, 1088872068 incidences, 14893542 pair
  intersections. At least 1073978526 words at 771728657 errors." and "4769 modes, 2166222587
  incidences, 18582533 pair intersections. At least 2147640054 words at 771741384 errors." exit 0.
  Margins over budget are 236,702 (P1) and 156,406 (P2), only 1.6% / 0.8% of the pair-repeat
  totals, so the C++ pair counter must be exact. Independent checks:
  (a) repo's own brute-force small boards (orders 8, 16, 32) pass, plus an extra order-32/4-anchor
  board (lq/small_board.log);
  (b) NEW: production geometry, order 64 with 4 anchors, subset sizes 3, 4, 5 (533 / 7,616 / 85,358
  root sets, three palette schemes each): C++ pair counts equal explicit enumeration
  (lq/small_board64.log);
  (c) NEW: brute force of `oriented_counter(64, size, {0,16,32,48})` against `signature_of`
  histograms, sizes 2..5 (465 / 4,839 / 37,666 / 233,012 signatures): 0 mismatches
  (lq/oriented_check.py). `signature_of` is additive over elements, so the verifier's per-singleton
  F_p check proves the product formula for every 17-set.
  Residual risk: the size-17 counts themselves are not cross-checked by a second independent
  implementation (only the same code validated at smaller sizes).
- Kernel-checked END TO END: 771,751,937 on both primes. `NamedProductionLists.First.failures` /
  `Second.failures` (second conjunct of `FourFailures`): `(P/2^128 : ℕ∞) < Lambda(interleavedCodeSet
  (κ := Fin width) (ReedSolomon.code (cyclicDomain g hg) (16·16777216)))(771751937/2^30)` for every
  width > 0, via `four_failures` → `TwoAnchorListWitness.cyclic_exceeds` (pigeonhole on the product
  class: 64·B < C(62,17) = 739,632,519,584,070 for all B ≤ 128,644,068,888). Domain = all 2^30 powers
  of the designated generator (`ReservedFiberList.cyclicDomain`), i.e. μ_n; a coset aμ_n gives the
  identical code, so the failure holds on every smooth coset. 771,751,937 = n-(17h+h-1), i.e. the
  same construction with g = 0.
- Strongest written+computed value with no gap found: 771,728,657 (P1), 771,741,384 (P2).

---------------------------------------------------------------------------------------------------

## 2. Lower endpoints: kernel-checked baseline

Frontier/InterleavedListJohnsonRank.lean `first_prime_four_rates` / `second_prime_four_rates`
(second conjunct `AtErrors D arity 268435456 536870913 (P/2^128)`): for EVERY injective
D : Fin 2^30 ↪ ZMod P and every arity, Lambda(interleaved RS[D, 2^28], 536,870,913/2^30) ≤ P/2^128.
Proof: `interleaved_lambda_le_length` (t = 536,870,911, 2^30·(2^28-1) < t^2, i.e. t^2 - n(k-1) = 1)
via `_HalfPredecessorRateQuarterObtuse.card_le_universe_of_equal_card_pair_inter_le` and
`ReedSolomon.Interleaved.agree_lt_of_mem_interleavedCodeSet`; all three files sorry-free.
Hypotheses hold at both primes (only `1073741824 ≤ P/2^128`, by decide). Hence first failure
≥ 536,870,914 on both primes, kernel-checked end to end.
No stronger kernel-checked rate-1/4 list safety exists for either budget: the next Lean bounds,
`CubicHahnJohnson.rate_quarter_johnson_plus_one` (≤ 6,442,450,994 at 536,870,914),
`MixedInclusionOmissionJohnson.rate_quarter_johnson_plus_one_mixed` (≤ 17,179,868,992),
`DrdosTightListBounds.production_j_plus_one_tight_interleaved_list_bounds` (86n),
exceed both budgets; `HintBoundaryShell.rate_quarter_j1_shell_B2*` are shell statements, not bounds.

---------------------------------------------------------------------------------------------------

## 3. P1 lower endpoint (claim: every word safe through 540,145,824 errors; Lo = 540,145,825)

t = 533,596,000 = ceil(sn), s = 9939/20000; budget n.

### Chain (all links)
- P1.1 [W] docs/research/proximity-gap/quarter-first-resonant-collisions.md (top level).
- P1.2 [C] scripts/probes/probe_quarter_first_resonant_collisions.py (arithmetic only; imports
  `products`, `B`, `D`, `P`, `STOCK`, `T` from probe_quarter_second_quartic_darboux.py, `linear` from
  probe_joint_list_contact_boards.py, `source`/`intersection`/`mean_order`/`intervals` from
  probe_quarter_uniform_four_term.py, `rank`/`upper_sqrt` from probe_linear_contact_quotient.py).
- P1.3 [W] quarter-list-second-quartic-darboux.md: quartic primary (order 11, cap 4, t' = ceil(61n/125)
  = 523,986,011, P = 11t', total degree cap 21, surplus 590,560,315); product exclusions (six adaptive
  rows + leading-coefficient block below 6d-2); order-3000 exclusion of D ≥ 6d-1.
- P1.4 [W] joint-list-contact-boards.md#products-of-derivative-degree-two-or-three and
  #one-large-linear-factor; sixteenth-list-adaptive-quotient.md (local cost envelope);
  sixteenth-list-joint-quotient.md#one-assignment-of-multiplicities-for-all-large-groups;
  sixteenth-list-quotient-jets.md (local rank C(r,h), quotient source).
- P1.5 [W] linear-contact-quotient.md#a-contact-order-forces-a-plane-intersection (I ≥ o²-o-1,
  Sylvester-resultant degree bound aD+b(D-d+1)-dab) and #excluding-large-groups-on-high-degree-factors
  (quotient criterion (2)).
- P1.6 [W] quarter-list-uniform-length.md#the-normalized-interpolation-board; half-list-uniform-length.md
  #a-source-bound-uniform-in-the-length (rounding inequality (1)) and #capturing-a-large-group (C(r,h));
  low-rate-uniform-lists.md#changing-the-normalized-weights.
- P1.7 [W] quarter-first-rational-observable.md#slopes-and-orders-below-the-exceptional-weight-interval
  (radial/nonradial sites, B_Y argument D ≥ t+2d-1-|J|, φ_a bounds, cubic discriminant, content
  argument, a=0 count); quarter-list-darboux-cofactors.md#reduction-to-a-rational-differential-equation;
  quarter-list-rational-midpoint.md (quadratic-discriminant bound Σo ≤ n+2E-2d used by the verifier's
  a=2, j=-1 branch; reached only through the cofactor note's "exterior factor tests" link).
- P1.8 [W] first-order-normalized-curve.md (isolated solutions ≤ b+(2b-2)d, family bound (n-d)/(t-d)),
  used for the a=0, D<4d-1 case.
- P1.9 [W] low-rate-named-adaptive-cofactors.md#exterior-words-at-the-first-prime-eighth-rate
  (at most 999 exterior words).
- P1.10 [W] eighth-list-resonant-collisions.md (local contact lemma; class weights 1/3; rank formula).
- P1.11 [W] quarter-list-darboux-cofactors.md#exceptional-collision-classes, #rank-of-the-polynomial-
  cofactors, #from-cofactor-relations-to-completely-split-fibers, #moving-branch-values; external:
  tame-cover specialization (Romagny–Wewers Thm 4.11, Rem. 4.15(ii)).
- Lean pieces on this path (none is a list theorem): Frontier/PrimeHDQuadraticDiscriminant.lean
  (local discriminant divisibility, used for the a=3 test), Frontier/FirstOrderIntegralFamilyCounts.lean
  (arithmetic), Frontier/LinearEquationContactBounds.lean (integer charge inequality),
  Frontier/ListScalarExtension.lean (scalar F→E monotonicity; NOT the interleaved→scalar reduction,
  which is written only and trivial). All sorry-free.

### What I re-derived (verdict per link)
- P1.2/P1.3/P1.4/P1.9 arithmetic: ran all verifiers, all reproduce (resonant: "safe through
  540,145,824"; quartic: rank 1,347,093,591, nullity 693,015,856, m ≤ 2; cofactors: rank 1,071,694,441;
  eighth resonant 707,327,426; joint boards: quarter 2n surplus 20,795,214,798,145).
- Foundations: I independently recomputed the local-rank formula
  C(r,h) = (h+1)r(r+1)/2 - Σ_l (2l+1-r)_+(l+h+1-r)_+ as the exact rank of the radial jet map
  (U,S,V) ↦ (u, uz, z+uz1) mod u^r for all r ≤ 12, h ≤ 8: 0 mismatches (lq/local_rank.py); checked
  convexity of C(·,h) numerically (lq/convexity.py); reconstructed the quotient criterion (count of
  local conditions modulo g is C(r,h)-C(r-o_x,h-v); with nondecreasing increments this gives Z), the
  adaptive cost bound (the E[o] terms cancel because coef = J(r)/s), the individual weighted-agreement
  cap rt+λnV0 (Σ_{x∈S_f}p_x ≤ d+(t-d)/|G|), the Markov count of eligible words, the mixed-Bézout
  resultant bound, the exterior-word Cauchy–Schwarz (Var(o) ≤ J+1/4 by completing the square), the
  intersection reserve b(o) = (o-1)^2+(o-2) plus one per exceptional slope (Noether formula), the
  local contact lemma (eigenvalue relation mλ = λ', I_P = 1 and I_P = 2 cases), the class-weight
  budget Σw_C ≤ nK - Σh0(o_x) (including the negative reserves at o ≤ 1), the cofactor rank as the
  number of distinct residue columns, the 6/M without-replacement correction, the Darboux/Lüroth
  descent and separability (degrees < p), Riemann–Hurwitz m ≤ (M-1)/(k0-1), the moving-branch
  inequality l ≤ b+7+6(b+2)u with u ≤ deg_Y B + 1 ≤ 5, and the Riccati count. All numerical
  comparisons reproduce in exact rationals.
- Verdict: [W], no gap found in the skeleton or in the steps listed above.

---------------------------------------------------------------------------------------------------

## 4. P2 lower endpoint (claim: safe through 549,755,813 errors; Lo = 549,755,814)

t = ceil(61n/125) = 523,986,011; budget 2n.

### Chain (all links)
- P2.1 [W] docs/research/proximity-gap/quarter-list-second-quartic-darboux.md (top level).
- P2.2 [C] scripts/probes/probe_quarter_second_quartic_darboux.py (arithmetic only).
- P2.3 [W] quarter-list-second-darboux.md (pole-count contradiction for m ≤ 2; structure).
- P2.4 [W] joint-list-contact-boards.md, sixteenth-list-adaptive-quotient.md,
  sixteenth-list-joint-quotient.md, sixteenth-list-quotient-jets.md (as P1.4).
- P2.5 [W] quarter-list-darboux-cofactors.md#reduction-to-a-rational-differential-equation (block
  bound o ≤ a+j+min(j,2)), #exceptional-collision-classes, #rank-of-the-polynomial-cofactors,
  #from-cofactor-relations-to-completely-split-fibers. (The moving-branch section is NOT needed.)
- P2.6 [W] first-order-normalized-curve.md (total degree ≤ 4: at most 4+6d isolated solutions).
- P2.7 [W] linear-contact-quotient.md (intersection estimate; quotient criterion).
- No Lean link carries any step of this chain.

### Verdicts
- Numbers: M = 2n-4L-21 = 2,040,109,447 (L = 26,843,545); rank ≤ 1,347,093,591; nullity
  693,015,856; m ≤ floor(2,040,109,446/693,015,855) = 2; 4+6d+4L+21 ≤ 2n; 6dM^2 < 2^157 — all
  recomputed / reproduced.
- Final step re-derived: for coprime A,B the field Y' = -A/B has total pole order
  max(deg_Y B, deg_Y A - 2) ≥ 3 at total degree 5; a degree-m ≤ 2 first integral gives a field
  -T_X/T_Y whose poles sit only at critical points with moving branch values, total ≤ 2m-2 ≤ 2.
  This is elementary and needs no good-reduction theorem.
- Block bound re-derived: the block {i+b = j+a, b+k = a+2} maps by the matrix C(k,l), which is
  unitriangular (j ≥ 2), [[1,1],[1,2]] (j = 1) or [1] (j = 0), hence o ≤ a+j+min(j,2).
- Verdict: [W], no gap found.

---------------------------------------------------------------------------------------------------

## 5. GAPS (precise missing lemmas; none invalidates a claimed value)

G1 (both lower endpoints; documentation-level). The cofactor proofs use "the affine plane intersection
   length of A,B is at most nK", summed over ALL affine common zeros (including non-received
   ordinates over grid abscissas and non-grid abscissas, which is where the exceptional collision
   classes live). The cited proof (linear-contact-quotient.md, "A contact order forces a plane
   intersection") only shows ord_x Res_Y(A,B) ≥ I at the single received point (x, y_x). Missing
   lemma: for coprime A,B ∈ k[X][Y] and every x ∈ k, ord_x Res_Y(A,B) ≥ Σ_{y∈k} I_{(x,y)}(A,B).
   This is standard (Fulton, intersection numbers via resultants) and true; it should be stated.

G2 (P1 only). The moving-branch step (quarter-list-darboux-cofactors.md#moving-branch-values) depends
   on an external specialization theorem for tame covers, applied to T: P^1_Y → P^1 over k(X) with k
   the algebraic closure of the scalarization field (char p, m ≤ 1654 < p). The note sketches but does
   not prove the descent to the original valuation ring. Needed statement: for a DVR R with
   algebraically closed residue field of characteristic p and a separable T ∈ Frac(R)(Y) of degree
   m < p whose branch labels and three marked unramified targets reduce to distinct points, the
   Möbius normalization sending three marked rational preimages to 0, 1, ∞ has coefficients in R with
   unit resultant, and every ramification point over a branch label lies in the strict henselization
   of R. This is consistent with Grothendieck's tame specialization; I found no error, but it is the
   one non-elementary input in the P1 chain.

G3 (P1, documentation). The P1 note does not mention two inputs its verifier uses below 5R: the
   quadratic-discriminant bound Σo_x ≤ n+2E-2d for a squarefree quadratic B (verifier branch
   a=2, j=-1, upper bound 1+2e-2R) and the content argument for repeated quadratic/cubic B. Both are
   written in quarter-list-rational-midpoint.md and quarter-first-rational-observable.md, reached only
   indirectly. I re-derived the discriminant valuations (≥1 at o=2, ≥2 at o=3, ≥2o-4 at o ≥ 4, hence
   ≥ o-1), so the bound is correct.

G4 (both). The interleaved→scalar reduction (map F^w → F(T), Σ a_i T^i) is written only; the Lean
   lemma `ListScalarExtension.lambda_le` is a different statement (scalar F ⊂ E). Trivial, not a real
   gap.

Residual risk (not gaps): the lower-bound chains are about 20 notes deep and have never been refereed
outside the authoring agents. I checked the steps listed in sections 3–4, not every lemma of every
note (e.g., the full normalized-curve pole calculus, the cubic-discriminant local orders beyond
reading the Lean statement, or every one of the 80 + 16 interval certificates beyond running them).

## 6. ERRORS
None found: no false step and no counterexample. The only inaccuracy is harmless and conservative:
the P1 note says "at most six" slopes at a nonradial site, but A_m(1,z)+zB_m(1,z) has degree at most
5 (deg_Y A ≤ 5, deg_Y B ≤ 4). Using 7 = b0+2 only weakens the bound.

## 7. Summary of certified values

| Endpoint | Claimed | (i) Kernel-checked end to end | (ii) Written proof, no gap found |
|---|---:|---:|---:|
| P1 lower (first failure ≥) | 540,145,825 | 536,870,914 (`InterleavedListJohnsonRank.first_prime_four_rates`) | 540,145,825 |
| P1 upper (failure at) | 771,728,657 | 771,751,937 (`NamedProductionLists.First.failures`) | 771,728,657 (with reproduced [C]) |
| P2 lower (first failure ≥) | 549,755,814 | 536,870,914 (`InterleavedListJohnsonRank.second_prime_four_rates`) | 549,755,814 |
| P2 upper (failure at) | 771,741,384 | 771,751,937 (`NamedProductionLists.Second.failures`) | 771,741,384 (with reproduced [C]) |

So the kernel-checked brackets are [536,870,914, 771,751,937] on both primes. The table's tighter
values rest on (lower) written hidden-derivative / Darboux arguments with arithmetic-only verifiers,
and (upper) a written construction plus a reproduced exact count that is not in Lean.
