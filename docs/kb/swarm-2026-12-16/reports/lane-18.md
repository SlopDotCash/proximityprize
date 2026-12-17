STATUS: EXHAUSTED

Lane 18 (hypergraph / higher-order MDS on roots of unity). The brief was executed in full. No
production statement is closed and nothing here moves a benchmark integer. What exists is: a
dictionary between the agreement-hypergraph machinery and the repository's SYZ arc, a complete
characteristic-zero classification of the order-3 higher-MDS failures of the dimension-three
Reed-Solomon code on `mu_{2^nu}` (four torsion-coset families, one of them new and asymmetric), the
involution lemma IL_3 for every `n = 2^nu` in characteristic zero (it was computed for `n <= 256`
and conjectured beyond), the reason the conic-torus construction of arXiv 2612.07795 avoids these
failures and `mu_n` does not, and a domain-free form of the in-tree rate-1/2 counterexample.

Everything below is a fixed-dimension (`k = 3`) or fixed-list-size (`L = 2`) statement unless it
says otherwise. None of it is a constant-rate capacity statement.

## 1. Results

### 1.1 Kernel-checked (Lean, standard axioms only)

File `ArkLib/Research/ProximityGap/Frontier/_S16L18PolygonInvolution.lean`
(namespace `ArkLib.ProximityGap.Frontier.S16L18`, one import:
`ArkLib.Data.CodingTheory.HigherOrderMDSOrderThreeFail`). All statements are unconditional.

| theorem | content |
|---|---|
| `involutionDet_eq_det` | 2612.07795 Lemma 2.6: `(a1-b2)(a2-b3)(a3-b1) - (a1-b3)(a2-b1)(a3-b2)` is the determinant of `[1, a_i+b_i, a_i b_i]` |
| `involutionDet_commonProd` | family P: three pairs with a common product are in involution (any commutative ring) |
| `involutionDet_antipodal` | family D: three antipodal pairs |
| `involutionDet_mirror` | family M: `{d,-d}` with two pairs satisfying `a2 a3 = d^2 = b2 b3` |
| `involutionDet_doubling` | family T: `{c, cSU}, {cS, cU^2}, {cS^2, -cU}` for all `c, S, U` (any commutative ring) |
| `involutionDet_example_mod97` | a member of T on `mu_16` in `F_97` with distinct products and no antipodal pair |
| `reedSolomonFrame_not_isHigherMDS_three_of_involution` | three pairwise disjoint pairs of evaluation points in involution => the dimension-3 Reed-Solomon frame is not order-3 higher MDS, over every field (the "if" half of 2612.07795 Lemma 2.5 in the in-tree `IsHigherMDS` language; subsumes the in-tree `..._of_commonPairSum`) |
| `..._of_commonPairProd`, `..._of_doubling` | corollaries for P (also subgroups of odd order, which have no antipodal pairs) and T |
| `lift_sub`, `dickson_fold`, `involutionDet_lift`, `involutionDet_lift_of_involution`, `involutionDet_lift_antipodal` | the Dickson pencil `L_theta = {y + theta/y}`: `x_a - x_b = (a-b)(1 - theta/(ab))`, folding `x -> x^2 - 2 theta`, closed form of the determinant on the lift, persistence of D for every `theta` |
| `fold_three_codewords` | for any nonconstant `g`, any `V != 0` and three distinct values there are a word and three distinct polynomials `0, pB, pC` of degree `deg V + deg g` agreeing with it on (everything off one fibre), (two fibres and the zeros of `V`), (two fibres and the zeros of `V`) |
| `weaklyPartitionConnected3_iff`, `tight_mds3_iff_balanced` | dictionary arithmetic (`omega`-level, see Section 2) |

`#print axioms` (raw `lake env lean` output, commit `2261a1b446`): every theorem above reports
`[propext, Classical.choice, Quot.sound]` or a subset (`involutionDet_commonProd`, `_mirror`,
`_doubling`, `_example_mod97`: `[propext, Quot.sound]`). No `sorryAx`, no warnings.

### 1.2 Exact probes (characteristic zero, reproducible)

**Theorem A (classification; exact probe, not kernel-checked).** Let `n = 2^nu >= 8`. Three
pairwise disjoint chords of the regular `n`-gon are concurrent or parallel (equivalently: three
disjoint pairs of `mu_n` are in involution; equivalently a degree-2 three-split pencil; equivalently
an order-3 higher-MDS violation of `RS_3(mu_n)` in characteristic zero) if and only if, up to
relabelling the pairs and their endpoints and complex conjugation, they belong to one of

* **P** `a1 b1 = a2 b2 = a3 b3` (three parallel chords; involution `x -> c/x`),
* **D** `b_i = -a_i` (three diameters; involution `x -> -x`),
* **M** `b3 = -a3`, `a1 b2 = a3^2 = b1 a2` (a diameter and two chords exchanged by the reflection in it),
* **T** `{c, cSU}, {cS, cU^2}, {cS^2, -cU}` (`c, S, U in mu_n`).

T is not described in the repository (the `mu_32` census counts such pencils without classifying
them) or in 2612.07795. Its members are in general fixed by no reflection and
no rotation; e.g. on the 16-gon the chords `{0,1}, {2,13}, {3,7}` (exponents) meet at a point of
modulus 1.342 that lies on no symmetry axis. The identity behind it uses `x^2 - y^2 = (x-y)(x+y)`
once on each side: both products equal `c^3 S (1-U^2)(S^2-U^2)`.

*Method.* For `n = 2^nu` the powers `1, zeta, ..., zeta^{n/2-1}` are a Z-basis of `Z[zeta]` and
`zeta^{n/2} = -1`, so a signed sum of roots of unity vanishes iff its terms cancel in pairs. The
determinant has 12 signed monomials, hence 10395 perfect matchings; each is a linear system
`M e = (n/2) tau (mod n)` solved uniformly in `n` by Smith normal form. This gives 1461 distinct
uniform cosets (uniform for `n >= 16`), 271 without a forced coincidence of two points, 16 maximal,
4 orbits under relabelling (48) and conjugation: sizes 1 (P, dimension 4), 1 (D, dimension 3),
6 (M, dimension 3), 8 (T, dimension 3). `n = 4, 8` are done by brute force.

*Checks.* Exhaustive exact comparison (set equality, not counts) at `n = 16` and `n = 32` in
`Z[zeta]`; at `n = 64` against an independent enumeration of all 105,432,705 marked triples
(two-prime filter, then exact). The classification reproduces the repository's `mu_32` census
(`dyadic-radius-successor-list-three.md`, Section 6): 2401 degree-2 classes, 2296 not a pullback.

| n | triples with a vertex at 1 | concurrent | all triples | concurrent | by family (vertex at 1) |
|---:|---:|---:|---:|---:|---|
| 8 | 315 | 30 | 420 | 40 | P 12, M+P 3, M+T 12, D+M 3 |
| 16 | 45,045 | 498 | 120,120 | 1,328 | P 264, T 96, M 72, M+T 36, D 12, D+M 9, M+P 9 |
| 32 | 2,548,665 | 4,410 | 13,592,880 | 23,520 | P 3024, T 672, M 504, M+T 84, D 84, D+M 21, M+P 21 |
| 64 | 105,432,705 | 34,890 | 1,124,615,520 | 372,160 | P 28320, T 3360, M 2520, M+T 180, D 420, D+M 45, M+P 45 |

**Theorem B (IL_3 for all 2-powers; exact probe, not kernel-checked).** For every `n = 2^nu`, a
point other than the centre that is not on the circle lies on at most three chords of the regular
`n`-gon. Equivalently every Moebius involution that is neither `x -> c/x` nor `x -> -x` has at most
three 2-cycles inside `mu_n`.

*Proof by the same engine.* Four chords through a point have eight distinct endpoints, and the
triples `(c1,c2,c3)` and `(c1,c2,c4)` are both in involution, so the 8-point configuration lies in
the intersection of two of the 16 maximal cosets (valid for `n >= 16`, where Theorem A is uniform).
All 256 intersections were computed; they have 286 components in total (uniform for `n >= 8`):
232 force two of the eight points to coincide, 13 force four parallel chords, 41 force four
diameters, and none is of any other kind. `n = 8` is done by brute force, and `n = 16, 32, 64`
are confirmed by brute force as well.

*Consequence.* `surveys/2026-11-29-list-inverse-theorem.md` proves IL_5 for all `n`, records IL_3 as
computed for `n <= 256` and conjectured beyond, and states the `c = 3` column of Corollary R1
(rate 1/4 from `n >= 512`, rate 1/8 from `n >= 4096`, rate 1/16 from `n >= 32768`) as conditional
on IL_3. With Theorem B that column is unconditional in characteristic zero, and by the survey's
norm transfer over `F_p` for `p = 1 mod n`, `p > 12^{n/2}`. This is a statement about lists at
agreement `k + 1` only. I did not edit the survey.

### 1.3 Probes over finite fields (p-sweeps)

* `mu_n` in `F_p`, `p = 1 mod n` (`_out_s16_l18_mds3_psweep.txt`, `_dense_n16.txt`, `_dense_n32.txt`):
  the characteristic-zero families are always present; extra ("accidental") triples appear for
  small `p`. `n = 16`: all 18,597 primes below `2*10^6` checked, accidents only at
  `p = 17, 97, 113, 193`. `n = 32`: all 2,110 primes below `4*10^5` checked, accidents at 69 of
  them, the largest `156353`; IL_3 fails mod `p` at 20 of them, the largest `32257`. The proven
  transfer threshold is `12^{n/2}`; the true one is not known. At production size (`n = 2^30`,
  159-bit `p`) the heuristic count of accidental triples is `n^6/(48 p)`, about `4 * 10^4`: a
  negligible proportion of the `2^174` triples, but not zero, so the characteristic-zero
  classification is not known to describe the prize field, and no argument available here would
  prove it does. The same heuristic for four concurrent chords gives `n^8/(384 p^2) << 1`, so IL_3
  is expected (not proved) to hold there.
* Norm-one group, `p = -1 mod n` (`_out_s16_l18_mds3_normone.txt`): the `n`-gon is then the set of
  `F_p`-points of `x^2 + y^2 = 1`. Same four families, same counts (498, 4410) at every tested
  `p >= 10^4`; among the 30 smallest primes accidents occur for `n = 16` only at `p <= 223`, and
  for `n = 32` still at `p = 3391`.
* Dickson pencil (`_out_s16_l18_conic_lift.txt`): see Section 3.

## 2. Dictionary: agreement hypergraphs <-> the SYZ arc

Three codewords `p_A, p_B, p_C` of `RS[D, k]` around a word, agreement sets `C_A, C_B, C_C`,
`m_XY = |C_X cap C_Y|`, `t = |C_A cap C_B cap C_C|`, `W_XY` the locator of `(C_X cap C_Y) \ T`.

| hypergraph language (BGM 2206.05256, GZ 2304.01403, AGL 2304.09445) | repository object |
|---|---|
| agreement hypergraph: vertices = codewords, one hyperedge per position | the triple `(C_A, C_B, C_C)` of `_SYZ36UnionGeneration` |
| reduced intersection matrix (RIM), kernel vector | in-budget syzygy `W_AB r_AB - W_AC r_AC + W_BC r_BC = 0`, `deg r_XY <= k-1-m_XY` (`_SYZ36`, `_SYZ38`); RIM kernel = degree-bounded part of the syzygy module |
| RIM has full column rank | `SYZ38.SylvesterInjective W_AB W_AC W_BC (k-1-m_AC) (k-1-m_BC)` |
| weak partition connectivity, 2-part partitions | "Koszul syzygy out of budget" `m_XY + m_XZ - t >= k` (`SYZ36.koszul_in_budget` is its negation; at rate 1/2 it is `SYZ37.koszul_out_of_budget_rate_half`) |
| weak partition connectivity, 3-part partition, `sum_e (|e|-1) >= 2k` | unknown count `sum (k - m_XY)` at most equation count `k - t` |
| both together | `S16L18.weaklyPartitionConnected3_iff` (kernel-checked equivalence of the two descriptions for band triples) |
| "generic evaluation points make every such RIM nonsingular" (GM-MDS => MDS(3)) | `SYZ40.UniformSylvesterInjective`, with `D = mu_n` in place of generic points |
| tight case of generalized Singleton (`sum` agreements `= n + 2k`) | perfectly balanced Hilbert-Burch pair `delta_1 = delta_2` (`SYZ44` degree-sum law; arithmetic in `S16L18.tight_mds3_iff_balanced`) |
| slack in the generalized Singleton bound | Hilbert-Burch imbalance `iota` (`_SYZ60Dictionary`) |
| dual form: error sets and a functional vanishing on `Z_{A_i} P_{<N-|A_i|}` | centre functional / apolar ideal `(g_1, g_2)`, `d_1 + d_2 = N + 1` (grand-challenge theory note, Section 2) |
| constant-kernel-vector failure in dimension 3 | three pairs in involution = degree-2 three-split pencil = concurrent chords (`dyadic-radius-successor-list-three.md`, `list-inverse` Lemma 3.3) |

So the hypergraph theorems are, for three codewords, exactly statements the SYZ arc already
formulated; nothing new had to be defined. What the dictionary says about the strip:

* The radius window where three codewords are forced to be singular-free by genericity is
  `delta < 1/3` at any rate (list size 2). The SYZ "interior band" `2n/3 < s` is this window.
* On `mu_n` the generic conclusion is false: `SYZ40.UniformSylvesterInjective` is refuted in-tree
  (`_SW1_F1_UniformSylvesterRefuted`, no-go map 2026-11-27 Section 3.4). The strip is dead as a
  uniform statement; this lane did not reopen it.
* The list budget of the prize statement is astronomically larger than 2, so order-3 failures do
  not contradict the target. They are obstructions to the *method* "prove capacity through
  MDS(l) for all l", not to the statement.

## 3. Why the conic torus succeeds and `mu_n` does not (arXiv 2612.07795)

The paper's `MDS(3)` codes evaluate at `x_y = y + theta/y`, `y` in a subgroup `S` of `F_q^*`,
`theta` of degree 3 over `F_q`. The mechanism, isolated:

1. `x_a - x_b = (a - b)(1 - theta/(ab))` (`lift_sub`). So the involution determinant on the lift is
   `Delta(theta) = L prod_lambda (1 - theta/(uv)) - R prod_rho (1 - theta/(uv))`
   (`involutionDet_lift`), a cubic in `theta` with `Delta(0) = L - R` the determinant on `S` and
   leading coefficient `-(L - R)/(a1 b1 a2 b2 a3 b3)`.
2. If `theta` has degree 3 over the field containing `S`, `Delta(theta) = 0` forces `Delta` to be a
   multiple of the minimal polynomial, i.e. either all four coefficients vanish or the product of
   the six points equals `N(theta)`. One equation on `mu_n` has become four.
3. All four coefficients vanish only for three antipodal pairs.

So `mu_n` is the fibre `theta = 0` of the pencil of domains `L_theta`, the unique fibre where a
single torsion equation decides singularity. Families P, M and T are singular at `theta = 0` and,
for each individual triple, at most one further value of `theta`
(`involutionDet_lift_of_involution`); family D is singular for every `theta`
(`involutionDet_lift_antipodal`).

Exact probe (`s16_l18_conic_lift.py`, `n = 16, 32`):

* `theta` of degree 3 over `F_p` with `N(theta)` outside `mu_n` (`n = 16`: `p = 97, 113, 193`;
  `n = 32`: `p = 193, 257, 353`): the singular triples on `L_theta` are exactly the 21
  (resp. 105) antipodal ones. With `N(theta)` inside `mu_n` extra failures do occur (`n = 32`,
  `p = 193`: 107 singular triples, two of them with `Delta` a nonzero multiple of the minimal
  polynomial), so the paper's norm condition is doing real work.
* `theta` in `F_p` itself, so that `L_theta` is a subset of the prime field: for `p ~ 10^9` and
  random `theta` the defect is again exactly family D (21, 105), against 498 and 4410 on `mu_n`.
  For `p ~ 10^6`, `n = 32` a few accidental triples appear (105 to 108), as the count
  `3 * #triples / p` predicts.

Two structural remarks:

* `L_theta` is as foldable as `mu_n`: `x -> x^2 - 2 theta` maps `L_theta` two-to-one onto
  `L_{theta^2}` (`dickson_fold`). So the multiplicative failures P, M, T are not a price of
  foldability. They are specific to the subgroup. Family D is the price of the symmetry `x -> -x`,
  which every two-to-one fold of this kind has.
* The prize statement fixes the domain to be a multiplicative subgroup or coset, so this is
  diagnosis, not a route: one cannot replace `mu_n` by `L_theta`.

## 4. The constant-rate shadow: folding forces the rate-1/2 failure

`fold_three_codewords` (kernel-checked) plus counting (`s16_l18_fold_family.py`, exact, `n = 16`
to `256`, on `mu_n` and on Dickson domains): if a domain of size `n = 4d` is the union of four
`d`-point fibres of a degree-`d` polynomial `g`, then `RS[domain, 2d]` has three codewords agreeing
with one word on `3d, 3d-1, 3d-1` points, i.e. within relative distance `1/4 + 1/n`, with total
agreement `9d - 2 > n + 2k` for `d >= 3`. This is the in-tree coset family
(`_SW1_F1_UniformSylvesterRefuted`), now seen to use only the fold map, not the group law. By the
same counting (paper computation, probed only for `m = 4`) the construction with `m` fibres and
`deg V = k - d - 1` violates the list-size-2 Singleton bound for `(m-3)d + 3 < k <= (m-2)d + 1`;
for 2-power `m` this covers rates in `(1/4, 1/2]`, `(5/8, 3/4]`, ... and no rate `<= 1/4`.

What this means at constant rate, stated carefully: the `k = 3` classification (Theorem A) is a
fixed-dimension result and says nothing at constant rate. The fold family is a constant-rate
statement, but only about list size 2, at radius `1/4 + 1/n`, which is below the Johnson radius
`1 - sqrt(1/2) = 0.293` at rate 1/2. It is harmless for the prize budget.

## 5. The genericity step in GM-MDS inductions, tested on roots of unity

In Lovett's proof (arXiv 1803.02523; in-tree `ArkLib/Data/CodingTheory/GMMDS/Lovett*.lean`) the
minimal-counterexample induction has moves of two kinds. Coordinate peeling
(`LovettInduction.pFam_factor`, factor out one `x - a_j`) and the block decompositions are
identities valid for arbitrary points. The merge branch of Lemma 2.5 (`LovettCoordMerge`,
`LovettMergeSubstitution`, `LovettMergeDescent`) **specialises two evaluation variables to a common
value** `a_{j*} := a_{n-1}`, which is why the statement is generalised to multiplicity vectors:
independence after the substitution gives independence before it. This proves that a determinant
is a nonzero *polynomial* in the evaluation points; the passage to actual points is Schwartz-Zippel
(`LovettDualSpanConnector`, `exists_embedding_det_eval_ne_zero`). That passage is the single
genericity step. For a fixed point set it is not available: two distinct roots of unity cannot be
merged, and "nonzero polynomial" does not give "nonzero at these points".

Test on roots of unity, smallest nontrivial case (`k = 3`, three 2-sets): the determinant is
`involutionDet`, a nonzero polynomial with 12 monomials, and its zero set on `mu_{2^nu}^6` is
exactly `P u D u M u T` (Theorem A): a proportion of order `1/n^2` of all triples
(1.1%, 0.17%, 0.033% at `n = 16, 32, 64`), against the Schwartz-Zippel bound `3/n`. So the
genericity step fails on `mu_n` on a thin but nonempty and completely explicit set, and the set is
a union of torsion cosets with no isolated points. This is in line with lane 17's finding for the
power-sum chart (`_S16L17PsumFiberTorsionCoset`: no sporadic torsion points there either), with the
difference that here one coset family (T) is not explained by any symmetry of the configuration.

## 6. Per-paper table

| paper | idea | in-repo object | what was tried | outcome |
|---|---|---|---|---|
| 2612.07795 Feneux-Neri-Santonastaso, MDS(3) from conic lifts | `[n,3]` code is MDS(3) iff no three disjoint secants concurrent; lift `y + theta/y` with `theta` cubic | `IsHigherMDS`, `reedSolomonFrame` (`HigherOrderMDS*.lean`); three-split pencils; `list-inverse` Lemma 3.3 | formalised Lemma 2.6 and the failure direction; classified all failures on `mu_{2^nu}`; isolated the lift mechanism; exact probes on `mu_n`, norm-one group, Dickson domains | Theorems A, B; Lean file; Section 3. Commits `fed208c607`, `2261a1b446` |
| 2206.05256 BGM; 2304.01403 GZ (not retrievable, known from AGL's account); 2304.09445 AGL | higher-order MDS <=> optimal list decoding; RIM; weak partition connectivity; GM-MDS | SYZ36-46, SYZ60, `GMMDS/`, `AGL24GMMDSInterface` | dictionary for three codewords | Section 2; `weaklyPartitionConnected3_iff`; the uniform statement on `mu_n` was already refuted in-tree |
| 2304.09445 AGL, Theorem 1.1 (`q >= n + k 2^{10L/eps}`) | random puncturing reaches capacity with linear alphabet | none | sampling transfer: a bad ball of the full code survives restriction to a random subset, so a random-puncturing theorem with pool `mu_N` would bound lists of the full code | refuted as a route, Section 7 item 3 |
| 2612.18372 Zullo, random puncturings of MRD codes | Schwartz-Zippel on an exponentially thin structured set (q-system) by additive polarisation | none (rank metric) | triage only: the Hamming analogue on the grid `mu_n^m` is ordinary Schwartz-Zippel, and it feeds the same sampling transfer | no new handle; same obstruction as above |
| 2612.22790 Couvreur-Tanisali-Zemor, inverse theorems for small Schur squares | `dim C^2 = 2 dim C` forces Reed-Solomon / elliptic structure | Schur-product material elsewhere in the repo | triage only | not hypergraph machinery; not pursued in this lane |
| 2610.31922 (cited by 2612.07795) | deterministic RS beyond Johnson | - | not fetched | open |

## 7. Refuted routes

1. **"Singular implies symmetric" (equivariant imbalance).** Conjecture: every order-3 failure on
   `mu_n` is stabilised by a nontrivial dihedral element, so failures could be enumerated by
   isotypic components. True for P, D, M and for the coset family. Refuted by family T: its generic
   member has trivial stabiliser (`n = 16`: 96 of the 498 marked triples are in T only).
2. **Uniform MDS(3) on `mu_n` (the strip).** Already refuted in-tree; Section 4 shows the failure
   is forced by foldability, so no smooth domain escapes it.
3. **Sampling transfer from random-puncturing theorems.** If random `n`-subsets of a pool `S` give
   `(L/(L+1)(1 - k/n - eps), L)` list decodability whenever `|S| >= n + k 2^{10L/eps}` (AGL
   Theorem 1.1; I did not verify line by line that the proof allows an arbitrary pool), then every
   full code `RS[S, k]` of rate `rho` inherits it with `n` close to `|S|`. The hypothesis forces
   `L/eps <= log2(1/rho)/10`, while beating the Johnson radius `1 - sqrt(rho)` needs
   `L/eps >~ 1/(2 rho)`. The transfer is correct and vacuous. It would also apply to every
   evaluation set, so it cannot see smoothness.
4. **2-adic valuation certificates.** Comparing `(1 - zeta)`-adic valuations of the two products
   gives a necessary condition for involution in characteristic zero; it does not survive
   reduction mod `p` and adds nothing to the matching criterion.
5. **Replacing the domain by a Dickson domain.** Removes P, M, T (Section 3) but is outside the
   prize statement and keeps D and the fold family.

## 8. Open leads, ranked

1. **Kernel-check Theorems A and B.** The matching lemma is elementary (`Z`-basis of `Z[zeta_{2^nu}]`;
   in-tree `LamLeungTwoPow` has the needed valuation law). The obstacle is size (10395 matchings),
   so a certificate-checking formalisation is needed, or a structural proof that organises the
   matchings by the 48-element relabelling group. Value: makes the `c = 3` thresholds of
   Corollary R1 kernel-checked for all `n`.
2. **The engine in dimension 4 and for list size 3.** The method (signed sum of roots of unity =
   union over perfect matchings of uniform cosets) applies to any determinant with few monomials.
   The next cases are the `(3,3,2)` and `(2,2,2,2)` patterns. The number of matchings grows
   quickly; orbit reduction is required. The question worth answering is whether new asymmetric
   families like T keep appearing, or whether T is a low-dimensional accident.
3. **Explicit transfer threshold for IL_3.** Accidental four-chord points occur for `n = 32` up to
   `p = 32257` at least; the proven bound is `12^{16}`. A resultant computation over the finitely
   many coset pairs of Theorem B would give the exact finite set of bad primes for small `n`.
4. **General `n`.** For `n` not a power of 2 the pairing lemma fails (Poonen-Rubinstein relations
   of length 3, 5, ...). The same engine with the Lam-Leung / Conway-Jones minimal relations of
   weight at most 12 would classify failures on `mu_n` for all `n`.
5. **Does a fold-free family exist at constant rate?** Section 4 shows the known constant-rate
   order-3 failure is fold-induced. Whether `mu_n` has a constant-rate order-3 failure that does
   not come from a fold map (the analogue of P, M, T at rate 1/2) is not known; the repository's
   three-split-pencil theorems restrict it but do not settle it.

## 9. Files

* Lean: `ArkLib/Research/ProximityGap/Frontier/_S16L18PolygonInvolution.lean`
* Probes (all under `scripts/probes/`, outputs `_out_<name>.txt`):
  `s16_l18_torsion_lib.py` (Smith normal form, uniform cosets),
  `s16_l18_polygon_concurrency.py` (classification, IL_3),
  `s16_l18_families_n64.py` (independent check at 64),
  `s16_l18_census_match.py` (reproduces the in-repo `mu_32` census),
  `s16_l18_mds3_psweep.py` (`sweep`, `dense`, `char0` modes),
  `s16_l18_mds3_normone.py`, `s16_l18_conic_lift.py`, `s16_l18_fold_family.py`.
* Commits on `claude/pp1216-l18-hypergraph-mds-roots-of-unity`: `fed208c607` (Lean file, classification
  and p-sweep probes), `2261a1b446` (Dickson pencil, fold family, `n = 64` check), `5fbbdc1e6e`
  (report, norm-one sweep, census reconciliation), and the commit carrying this line.
* The Lean module also builds as a module:
  `./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier._S16L18PolygonInvolution`
  completed successfully. It is a leaf and is not imported by any aggregate file.
* Papers were read outside the checkout. No existing file was modified.
