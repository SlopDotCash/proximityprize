STATUS: EXHAUSTED

Lane 18 (hypergraph / higher-order MDS on roots of unity), three rounds (round 3: 2026-12-17, a
second worker after the first hit a usage limit). No production statement is
closed and nothing here moves a benchmark integer. What exists:

* **Kernel-checked (round 2):** the involution lemma IL_3 for every `n = 2^nu` in characteristic 0
  (`card_chords_le_three_charZero`), together with the classification of concurrent chord triples
  it rests on (`triple_in_coset`, `n >= 16`). IL_3 had been computed for `n <= 256` and conjectured
  beyond. No `native_decide`.
* a dictionary between the agreement-hypergraph machinery and the repository's SYZ arc;
* the complete characteristic-0 list of order-3 higher-MDS failures of the dimension-three
  Reed-Solomon code on `mu_{2^nu}` (four torsion-coset families);
* exact finite sets of primes at which that classification, and IL_3, fail to transfer to `F_p`
  for `n = 16, 32, 64`;
* the reason the conic-torus construction of arXiv 2612.07795 avoids these failures and `mu_n` does
  not, and a domain-free form of the in-tree rate-1/2 counterexample;
* a first map of dimension four, list size 2 (pattern `(3,3,2)`) and list size 3 (pattern
  `(3,3,3,3)`), where asymmetric families are the rule;
* **kernel-checked (round 3):** the local step of the survey's Theorem R1 with `c = 3`
  (`card_rawMembers_le_three`: a non-dihedral `(e-2)`-set lies in at most three raw members of the
  list at agreement `k + 1`), and an asymmetric two-parameter family for dimension four, list
  size three (`cubicDet_family`), the analogue of family T.

**Correction to round 1 (prior art).** Round 1 presented family T, and Theorems A and B, as new.
That was wrong for concurrency points inside the circle: those parts are the case `n = 2^nu` of
Poonen and Rubinstein (1998). Section 1.2 states exactly what is known and what is not; the Lean
docstrings and the survey note now cite the paper.

**Correction to round 1 (heuristic).** Round 1 said the heuristic number of accidental concurrent
triples at production size is about `4 * 10^4`. Accidents come in rotation orbits of size `n`; the
quantity that matters is the expected number of orbits, about `4 * 10^-5` per prime (Section 1.4).

Everything below is a fixed-dimension (`k = 3` or `4`) or fixed-list-size statement unless it says
otherwise. None of it is a constant-rate capacity statement.

## 1. Results

### 1.1 Kernel-checked (Lean, standard axioms only)

**(a) `ArkLib/Research/ProximityGap/Frontier/_S16L18InvolutionLemmaThree.lean`** (namespace
`ArkLib.ProximityGap.Frontier.S16L18IL3`; imports `LamLeungTwoPow` and one Mathlib file).

| theorem | statement | status |
|---|---|---|
| `card_chords_le_three_charZero` | `F` any field of characteristic 0, `k` any natural number, `(p, q) != (0, 0)`, `p q != 1`: at most three two-element sets `{a, b}` of `2^k`-th roots of unity in `F` satisfy `a + b = p + q ab` | unconditional |
| `card_chords_le_three`, `no_four_chords`, `no_four_chords_exponents` | the same for a field containing a primitive `2^(m+1)`-th root of unity, `m >= 3`, in counting, point and exponent form | unconditional (char 0) |
| `triple_in_coset` | char 0, `n = 2^(m+1) >= 16`: three chords of `mu_n` on a common line `a + b = p + q ab` with distinct endpoints lie in one of sixteen explicit cosets (families P, D, M, T) | unconditional (char 0) |
| `card_chords_le_three_of_classifies` | IL_3 in **any** field with a primitive `2^(m+1)`-th root of unity in which the classification (`ClassifiesTriples`) holds | **conditional** on `ClassifiesTriples`; proved here only in characteristic 0 |
| `prove_sound` | soundness of the prover (elimination with odd pivots, halving `2y = 0` into `y = 0 or y = n/2`, pairing of a balanced list) in an abstract exponent group | unconditional |
| `stageA_check`, `stageB_check` | the two kernel computations (`decide +kernel`; 4801 nodes; 256 coset pairs) | unconditional |
| `bal_of_sum_eq_zero` | from in-tree `LamLeungTwoPow.vanishing_iff_antipodal_coeffs`: a list of `2^(m+1)`-th roots of unity with zero sum is invariant under `x -> -x` as a multiset | unconditional (char 0) |
| `card_rawMembers_le_three` (round 3) | `F` of characteristic 0, `Phi : F[X] ->_l[F] F` any linear functional, `Z` any polynomial, `(A, B, C) = (Phi Z, Phi (X Z), Phi (X^2 Z))` of type *other* (`B != 0`, `(A, C) != (0, 0)`, `B^2 != A C`): at most three two-element sets `{x, y}` of `2^k`-th roots of unity have `Phi(Z (X - x)(X - y)) = 0` | unconditional (char 0) |
| `functional_quadratic` | `Phi(Z (X-x)(X-y)) = Phi(X^2 Z) - (x+y) Phi(X Z) + xy Phi(Z)` | unconditional |

`(p, q) != (0, 0)`, `p q != 1` says the Moebius involution `x -> (p - x)/(1 - q x)` is neither
`x -> -x`, nor degenerate; `x -> c/x` is not of this shape at all. So this is IL_3 of
`surveys/2026-11-29-list-inverse-theorem.md` (Computation 3.5) in algebraic form. Over `C` it says:
a point other than the centre and off the circle lies on at most three chords of the regular
`2^k`-gon.

What it says about lists, so that it is not read as more. `card_rawMembers_le_three` is the exact local step of the survey's Theorem R1 with `c = 3`, stated in the survey's own language: with the received word written as its syndrome functional `Phi` and `Z = Z_R` the locator of an `(e-2)`-set `R` (`e = n - k - 1`), the sets `R u {x, y}` with `Phi(Z_R (X-x)(X-y)) = 0` are the raw members of the list at agreement `k + 1` that contain `R` (survey Section 0 and Lemma 3.1), and the theorem says that an `R` of type other lies in at most three of them. That is the only place IL_c enters Theorem R1 ("each other-type `R` lies in at most `c` raw members, so `sum_T nu(T) <= c C`"). The survey's Theorem R1 bounds lists of
`RS[mu_n, k]` at agreement **exactly `k + 1`** in terms of a constant `c` valid in the involution
lemma; its Corollary R1 had a `c = 3` column marked "proved for `n <= 256`, conditional on IL_3
beyond" (rate 1/2 from `n >= 64`, 1/4 from `n >= 512`, 1/8 from `n >= 4096`, 1/16 from
`n >= 32768`). The Lean theorem supplies that hypothesis for all `n = 2^nu` in characteristic 0.
Theorem R1 and Corollary R1 themselves are written proofs with probe-computed class counts; they
are **not** formalised, so the list statement is not kernel-checked. It concerns agreement `k + 1`
only, in characteristic 0. Over `F_p` it needs `ClassifiesTriples`, which holds when `p` divides
no norm of a nonzero twelve-term determinant; `p > 46^(n/4)` suffices for `n <= 64` by computation
(`12^(n/2)` in general), and that is far above any 256-bit prime once `n >= 256`. Nothing follows
for `n = 2^30` over a prize prime, for any smaller agreement, or for proximity gaps.

**(b) `_S16L18PolygonInvolution.lean`** (round 1; namespace `...S16L18`; one import,
`HigherOrderMDSOrderThreeFail`). All statements unconditional.

| theorem | content |
|---|---|
| `involutionDet_eq_det` | 2612.07795 Lemma 2.6: `(a1-b2)(a2-b3)(a3-b1) - (a1-b3)(a2-b1)(a3-b2)` is the determinant of `[1, a_i+b_i, a_i b_i]` |
| `involutionDet_commonProd`, `_antipodal`, `_mirror`, `_doubling` | the determinant vanishes on families P, D, M, T (any commutative ring) |
| `involutionDet_example_mod97` | a member of T on `mu_16` in `F_97` with distinct products and no antipodal pair |
| `reedSolomonFrame_not_isHigherMDS_three_of_involution` | three pairwise disjoint pairs of evaluation points in involution => the dimension-3 Reed-Solomon frame is not order-3 higher MDS, over every field (the "if" half of 2612.07795 Lemma 2.5 in the in-tree `IsHigherMDS` language; subsumes the in-tree `..._of_commonPairSum`) |
| `..._of_commonPairProd`, `..._of_doubling` | corollaries for P (also subgroups of odd order) and T |
| `lift_sub`, `dickson_fold`, `involutionDet_lift`, `involutionDet_lift_of_involution`, `involutionDet_lift_antipodal` | the Dickson pencil `L_theta = {y + theta/y}` (Section 3) |
| `fold_three_codewords` | Section 4 |
| `weaklyPartitionConnected3_iff`, `tight_mds3_iff_balanced` | dictionary arithmetic (Section 2) |

**(d) `_S16L18DimFourListThree.lean`** (round 3; imports `Mathlib.Tactic` only; namespace
`...S16L18Dim4L3`). `cubicDet_family`: in every commutative ring with `w^2 = -1`, for all `S, U`,
the four triples `{S U^2, w U^2, -S}, {-U, w S^2 U, U}, {-S U^2, S, w}, {-S U, S U, w U}` have
linearly dependent split cubics (the determinant of the rows `(1, e1, e2, e3)` equals
`w S^3 U^4 (S^2-1)(U-1)^3(U+1)(w^2+1)`). `cubicDet_smul`: homogeneity (rotation). Unconditional
polynomial identities, axioms `[propext, Quot.sound]`; the reduction of the order-4 higher-MDS
condition to the determinant is not formalised (Section 1.5).

**(c) `_S16L18DimFourDoubling.lean`** (round 2; imports `Mathlib.Tactic` only):
`secantPlaneDet_familyOne`, `secantPlaneDet_familyTwo`, `secantPlaneDet_smul`: two explicit
one-parameter families on which the dimension-four `(3,3,2)` binomial vanishes identically, in
every field (Section 1.5). These are polynomial identities; the reduction of the higher-MDS
condition to the binomial is not formalised.

`#print axioms`, from the log of
`./scripts/lake-locked.sh build ...Frontier._S16L18InvolutionLemmaThree ...Frontier._S16L18DimFourDoubling`
("Build completed successfully (6387 jobs)", no warnings from these files): every theorem listed in
(a) reports `[propext, Classical.choice, Quot.sound]`; (c) reports that or `[propext, Quot.sound]`;
(b) as in round 1 (`[propext, Classical.choice, Quot.sound]` or a subset). No `sorryAx`, no
`Lean.ofReduceBool`. Round 3 re-ran `scripts/pg-iterate.sh` on all four files after its edits
(`_S16L18PolygonInvolution`, `_S16L18InvolutionLemmaThree` with the two new theorems,
`_S16L18DimFourDoubling`, `_S16L18DimFourListThree`): all OK, every `#print axioms` line inside
`{propext, Classical.choice, Quot.sound}`; `card_rawMembers_le_three` and `functional_quadratic`
report `[propext, Classical.choice, Quot.sound]`, `cubicDet_family` and `cubicDet_smul`
`[propext, Quot.sound]`. No `sorry`, no `native_decide`.

### 1.2 Prior art: what is known and what is not

B. Poonen and M. Rubinstein, *The number of intersection points made by the diagonals of a regular
polygon*, SIAM J. Discrete Math. 11 (1998) 135-156, arXiv:math/9508209 (read in full for this
round). They treat three diagonals of a regular `n`-gon meeting at a point **inside** the circle.
With the six endpoints cutting the circle into arcs `2 pi U, 2 pi X, 2 pi V, 2 pi Y, 2 pi W, 2 pi Z`
the condition is `sin(pi U) sin(pi V) sin(pi W) = sin(pi X) sin(pi Y) sin(pi Z)`, `U + ... + Z = 1`,
and their Theorem 4 lists all rational solutions: (1) the *trivial* ones, `U + V + W = 1/2` and
`(X, Y, Z)` a permutation of `(U, V, W)`; (2) four one-parameter families; (3) 65 sporadic
solutions. Families (2) and (3) need `6 | n`. Their introduction states the consequence: for
`n > 4` the largest number of diagonals through a point other than the centre is 2 for `n` odd,
3 for `n` even and not divisible by 6, 5 for `6 | n` and `30` not dividing `n`, 7 for `30 | n`
(exceptions `n = 6, 12`). They credit Bol (1936) with a complete solution, and Heineken and
Harborth with all three-diagonal intersections for `n` not divisible by 6.

How the lane's statements relate:

| statement | status |
|---|---|
| Theorem A for concurrency points **inside** the circle (`n = 2^nu`: only D, M, T) | **known**: Poonen-Rubinstein Theorem 4(1) specialised to `n = 2^nu`. D is the arc pattern `(U,W,V,U,W,V)` (opposite arcs equal), M is `(U,U,V,W,W,V)` (a transposition), T is `(U,U,V,V,W,W)` (the identity permutation) |
| family T | **interior members known, exterior members not**: the members of T whose three chords meet *inside* the circle are the trivial solution `(U,U,V,V,W,W)`. With points at angles `0, alpha, 2 alpha, 2 alpha + beta, 2 alpha + 2 beta, 2 alpha + 2 beta + gamma`, `alpha + beta + gamma = pi`, the three long diagonals are `{c, cSU}, {cS, cU^2}, {cS^2, -cU}` with `S = e^{i alpha}`, `U = e^{i(alpha + beta)}`. Their Figure 3 ("a surprising trivial solution for the 16-gon", a concurrency point on no line of symmetry) is a member of T. T as an algebraic family also has members meeting **outside** the circle (16-gon: `{0,1}, {2,13}, {3,7}`, point of modulus 1.342), and so does M (16-gon: `{0,8}, {14,15}, {2,1}`, modulus 1.180); the paper does not treat these (its equation (1) is derived for crossing chords) |
| Theorem B (at most 3 chords) for points **inside** the circle | **known**: Poonen-Rubinstein for `n` even, `6` not dividing `n` |
| Theorem A for points **outside** the circle and for parallel triples (family P); i.e. the complete zero set of the determinant on `mu_{2^nu}^6` | not found in the literature searched (the paper, its references as listed there, OEIS A146212, two web searches). The method is the classical one, so this is at most a routine extension |
| Theorem B for points outside the circle; the algebraic form over any field of characteristic 0 | same remark. The survey note already called IL_3 "the exterior-point analogue of Poonen-Rubinstein's interior concurrency bound" and left it conjectured |
| torsion-coset formulation, the MDS(3) / involution reading (via 2612.07795), the kernel-checked proof, the modular sweeps and exact bad-prime sets | this lane |

Independent check against published numbers. OEIS A146212 counts the intersection points of all
lines through two vertices of a regular `n`-gon (inside and outside). If IL_3 holds, that count is
`n + 1 + N_pairs - 2 O(n)` with `N_pairs = 3 C(n,4) - (n/2)[C(n/2,2) + C(n/2-1,2)] - C(n/2,2)` and
`O(n)` the number of concurrent triples of types M and T. The classification gives
`O(n) = 16, 544, 6720, 64640` for `n = 8, 16, 32, 64` (equal to `n (7 n^2 - 72 n + 176)/24` at
these four values; a fit, not proved for larger `n`), hence `145, 3969, 90753, 1745665`, which are
the OEIS values (`s16_l18_oeis_a146212.py`; direct count for `n <= 32`). OEIS lists the even-`n`
formula as empirical.

### 1.3 Exact probes (characteristic zero, reproducible)

**Theorem A (classification; kernel-checked for `n >= 16` as `triple_in_coset`, exact probe for
`n = 8`; interior case known, Section 1.2).** Let `n = 2^nu >= 8`. Three
pairwise disjoint chords of the regular `n`-gon are concurrent or parallel (equivalently: three
disjoint pairs of `mu_n` are in involution; equivalently a degree-2 three-split pencil; equivalently
an order-3 higher-MDS violation of `RS_3(mu_n)` in characteristic zero) if and only if, up to
relabelling the pairs and their endpoints and complex conjugation, they belong to one of

* **P** `a1 b1 = a2 b2 = a3 b3` (three parallel chords; involution `x -> c/x`),
* **D** `b_i = -a_i` (three diameters; involution `x -> -x`),
* **M** `b3 = -a3`, `a1 b2 = a3^2 = b1 a2` (a diameter and two chords exchanged by the reflection in it),
* **T** `{c, cSU}, {cS, cU^2}, {cS^2, -cU}` (`c, S, U in mu_n`).

T is the Poonen-Rubinstein trivial solution with arcs `(U,U,V,V,W,W)` (Section 1.2); it was not
described in the repository (the `mu_32` census counts such pencils without classifying them) or
in 2612.07795. Its members are in general fixed by no reflection and no rotation; e.g. on the
16-gon the chords `{0,1}, {2,13}, {3,7}` (exponents) meet at a point of modulus 1.342, outside the
circle, on no symmetry axis. The identity behind it uses `x^2 - y^2 = (x-y)(x+y)` once on each
side: both products equal `c^3 S (1-U^2)(S^2-U^2)`.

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

**Theorem B (IL_3 for all 2-powers; kernel-checked as `card_chords_le_three_charZero`; interior
case known, Section 1.2).** For every `n = 2^nu`, a
point other than the centre that is not on the circle lies on at most three chords of the regular
`n`-gon. Equivalently every Moebius involution that is neither `x -> c/x` nor `x -> -x` has at most
three 2-cycles inside `mu_n`.

*Proof by the same engine (round-1 probe; the Lean proof follows the same plan with a different
case organisation).* Four chords through a point have eight distinct endpoints, and the
triples `(c1,c2,c3)` and `(c1,c2,c4)` are both in involution, so the 8-point configuration lies in
the intersection of two of the 16 maximal cosets (valid for `n >= 16`, where Theorem A is uniform).
All 256 intersections were computed; they have 286 components in total (uniform for `n >= 8`):
232 force two of the eight points to coincide, 13 force four parallel chords, 41 force four
diameters, and none is of any other kind. `n = 8` is done by brute force, and `n = 16, 32, 64`
are confirmed by brute force as well.

*Consequence.* See Section 1.1(a) for exactly what this gives for lists (agreement `k + 1` only,
characteristic 0, Theorem R1 itself not formalised). The survey note
`surveys/2026-11-29-list-inverse-theorem.md` now carries a dated update paragraph at
Computation 3.5 with the Lean reference and the Poonen-Rubinstein citation; nothing else in it was
changed.

### 1.4 Finite fields: exact bad primes, the transfer threshold, and `n = 2^30`

**Exact sets (`s16_l18_bad_primes.py`, `s16_l18_bad_primes_n64.py`).** A prime `p` has an
accidental concurrent triple on `mu_n` (in any field of characteristic `p` containing `mu_n`) iff
`p` divides the norm `N(D)` of a nonzero value `D in Z[zeta_n]` of the twelve-term determinant.
The norms of all triples were computed exactly (integer tower `Q(zeta_n) > ... > Q`), factored,
and IL_p was then computed directly at every bad prime `p = 1 mod n`.

| n | distinct nonzero norms | max `abs N(D)` | primes `p = 1 mod n` with an accidental triple | largest | primes `p = 1 mod n` where IL_3 fails | largest |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 58 | `2458624` | 4: `17, 97, 113, 193` | 193 | 2: `17, 97` | 97 |
| 32 | 521 | `2458624^2` | 69 | 156,353 | 20 | 32,257 |
| 64 | 11,940 | `2458624^4` | 2,117 | 76,615,939,073 | 213 | 708,158,977 |

So, for these `n` (exact computation plus the reduction argument; primes `p = 1 mod n`
throughout): for `n = 16` the characteristic-0 classification holds over `F_p` except at
`17, 97, 113, 193` and IL_3 holds except at `17, 97`; for `n = 32` the classification holds for
every `p > 156353` and IL_3 for every `p > 32257`; for `n = 64`, for every `p > 76615939073` and
every `p > 708158977` respectively.
These replace the round-1 sweeps (which had found the same lists for `n = 16, 32` without a proof
of completeness) and the bound `12^(n/2)` (`4.3 * 10^8`, `1.8 * 10^17`, `3.4 * 10^34`). Odd primes
`p != 1 mod n` dividing a norm are listed in the outputs as well (largest: 223, 94079 for
`n = 16, 32`).

Related work on main (read, not duplicated): lane 03, `swarm-2026-12-16-transfer-overdetermined.md`, uses the same "all primes at once from characteristic-0 norms" method for split pencils with three completely split fibres of degree `d = 3, 4, 5` on `mu_16` and `mu_32`; the involution case here is `d = 2`.

**The general bound.** `abs N(D) <= (sum_j c_j^2)^(n/4)` where `D = sum_{j < n/2} c_j zeta^j`
(arithmetic-geometric mean over the `n/2` embeddings and Parseval). The largest `sum c_j^2` over
triples with distinct endpoints and `D != 0` is 46 for `n = 16, 32, 64`, so every bad prime is at
most `46^(n/4) = 2.604^n` there; the largest norm that occurs is `2458624^(n/16) = 2.509^n`, so
the norm bound is essentially attained. The largest bad primes above are `2^7.6, 2^17.3, 2^36.2`
(classification) and `2^6.6, 2^15.0, 2^29.4` (IL_3): the exponent roughly doubles with `n`. On
this evidence the true transfer threshold is itself exponential in `n` (about `2^(0.5 n)`); it is
not an artefact of the norm bound. No threshold statement can reach `n = 2^30`.

**Density of bad primes (`n = 64`, `hist` mode).** Every prime `p = 1 mod 64` below `2^16` is bad;
the proportion of bad primes then falls: `0.50` in `[2^18, 2^19)`, `1.5 * 10^-2` in
`[2^22, 2^23)`, `6.8 * 10^-4` in `[2^25, 2^26)`, about `1.3 * 10^-6` in `[2^30, 2^31)`, and four
bad primes in total above `2^31`. The naive estimate "each dihedral orbit of triples is accidental
with probability `1/p`", i.e. a proportion `min(1, n^5/(96 p))`, overestimates this by a factor
that grows from about 20 at `2^21` to several thousand at `2^30`: the `10^7` Galois classes of
triples have only 11,940 distinct norms.

**What this gives at `n = 2^30` for the prize primes (`p` about `2^158`).** Analysis only.

* The naive estimate for the expected number of accidental dihedral orbits of triples at one
  prime is `n^5/(96 p)`, about `2^-14.6 = 4 * 10^-5`. (Round 1 quoted `n^6/(48p)`, the number of
  triples, which counts each orbit `2n` times.) For IL_3 the corresponding estimates are
  `7 n^4/(96 p)`, about `2^-42` (a characteristic-0 M or T triple acquiring a fourth chord), plus
  a negligible term for two simultaneous accidents. The data for `n <= 64` say the naive estimate
  errs on the high side. So: **IL_3 can perfectly well hold modulo the prize primes, and
  heuristically it does with overwhelming likelihood; so does the full classification, with
  likelihood about `1 - 4 * 10^-5` per prime. Neither is proved, and no method used here could
  prove either for a specific prime**: the only handle is `p` not dividing `N(D)`, and these norms
  are of size up to `2.5^n`.
* The kernel-checked `card_chords_le_three_of_classifies` isolates what would be needed: IL_3 over
  `F_p` follows from the classification over `F_p`, in any characteristic.

**Almost all primes (the mechanism of lane 20, applied to this problem).** Analysis only; not
formalised; an almost-all statement says nothing about a particular prime. For a nonzero `D`, the
number `j_p(D)` of primes of `Z[zeta_n]` above `p` dividing `D` satisfies
`sum_{p in [X, 2X]} j_p(D) log p <= log abs N(D) <= (n/4) log 46`. Summing over the `n^6/48`
triples, using that the count of accidental triples is the same for each of the `n/2` primes above
`p`, and that a prime with one accidental triple has at least `n/2` of them (rotations; a set of
six points is fixed by at most the half turn), the number of primes `p = 1 mod n` in `[X, 2X]`
with an accidental triple is at most `n^5 log(46) / (48 log X)`. Against about `2X/(n log X)`
primes in that range (asymptotics for primes in progressions to moduli that are powers of a fixed
prime are known for moduli up to a fixed power of `X`, Gallagher 1972; I did not re-derive the
admissible exponent, and `n = X^0.19` here), the proportion of bad primes is at most about
`n^6 / (25 X)`.

* At `X = 2^158` this is below 1 only for `n <= 2^27`; at `n = 2^30` it is `2^17`, i.e. vacuous.
  The first moment loses a factor of order `n` against the naive estimate (it must allow one `D`
  to be divisible by `(n/4) log 46 / log X` primes of norm about `X`), exactly as in lane 20's
  brief.
* At `n = 2^30` it is non-vacuous for `X >= 2^176` or so: for all but a proportion about
  `2^(176-x)` of the `x`-bit primes `p = 1 mod 2^30`, the classification, IL_3, and hence the
  hypothesis of the survey's `c = 3` column hold over `F_p`.
* The part of IL_3 coming from characteristic-0 triples can be pushed further: the configurations
  "M or T triple plus a fourth chord" number about `7 n^5/48`, and the same argument bounds the
  proportion of primes at which one of them becomes concurrent by about `0.28 n^5 / X`, which is
  `2^-10` at `n = 2^30`, `X = 2^158`. But IL_3 can also fail through a four-chord point none of
  whose triples is a characteristic-0 one, and bounding those needs the triple bound above. Using
  both vanishing determinants does not help: `P^2 | D_3 D_4` doubles the multiplicity and the
  log-norm alike.
* So an almost-all-primes version of IL_3 at `n = 2^30` and 158-bit primes is **not** provable by
  the first moment; it is short by a factor about `2^17`. A second-moment or large-sieve input, the
  subject of lane 20, is what would be needed; nothing in this lane supplies it.

**Round-1 sweeps (kept).** `_out_s16_l18_mds3_psweep.txt`, `_dense_n16.txt`, `_dense_n32.txt`
(all primes `p = 1 mod n` below `2 * 10^6` resp. `4 * 10^5`; consistent with the exact sets
above); norm-one group, `p = -1 mod n` (`_out_s16_l18_mds3_normone.txt`): same four families, same
counts at every tested `p >= 10^4`, accidents for `n = 16` only at `p <= 223` (223 is the largest
bad prime `!= 1 mod 16` above) and for `n = 32` still at `p = 3391`. Dickson pencil: Section 3.

### 1.5 Dimension four: pattern `(3,3,2)`

For `RS_4` the order-3 condition on index sets of sizes `(3,3,2)` (the only sizes with
`sum = 2k`, each at most `k - 1`) says that the planes through `J_1`, `J_2` on the twisted cubic
and the secant through `J_3 = {a, b}` have no common point. With `f_i = prod_{x in J_i} (X - x)`
it fails iff

    f_1(a) f_2(b) = f_1(b) f_2(a),   i.e.   prod_{x in J_1} g(x) = prod_{y in J_2} g(y),  g(x) = (a - x)/(b - x).

(If `J_1` and `J_2` share one point this is the dimension-three involution condition; within the
pattern's non-degeneracy conditions there are no solutions with `J_3` meeting `J_1 u J_2` or with
`J_1`, `J_2` sharing two points. So only eight distinct points are searched.) The condition is a
binomial with 6 + 6 differences, so the additive matching engine (128 monomials) is out of reach,
but a multiplicative one is available: for `n = 2^nu` the numbers `abs(1 - zeta^j)`, `j` odd,
`0 < j < n/2`, are multiplicatively independent (cyclotomic units of prime-power conductor), and
`1 - zeta^d` is the product of `1 - zeta^j` over the `2^s` solutions of `2^s j = d`, `s = v_2(d)`.
So the modulus equation holds iff two multisets of odd classes coincide. The dimension-three
determinant is a binomial too (3 + 3 differences), and family T is exactly "one duplication
`1 - x^2 = (1 - x)(1 + x)` on each side".

Exact probe (`s16_l18_dim4_332.py`: product collisions modulo two 31-bit primes, then exact
verification in `Z[zeta]`; `a = zeta^0`, all `b`, eight distinct points):

| n | solutions | termwise | duplication type | with a dihedral symmetry | per odd `b` | at `b = n/2` |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0 | | | | | |
| 16 | 1,100 | 232 | 868 | 4 | 82 | 192 |
| 32 | 25,188 | 4,152 | 21,036 | 12 | 756 | 4,032 |
| 64 | 267,956 | 47,320 | 220,636 | 28 | 3,604 | 47,040 |
| 128 | 2,383,124 | 447,000 | 1,936,124 | 60 | 15,444 | 446,400 |

"Termwise" means the six differences on the two sides agree up to sign and order; "duplication
type" means they do not, so the relation needs the duplication identity. "Dihedral symmetry" means
a nontrivial `x -> +-x + c` preserving `{a, b}` and `{J_1, J_2}`. The multiset identity of odd
classes was confirmed for every solution at `n = 16, 32, 64` (`s16_l18_dim4_profiles.py`).

Answers to the question put to this lane:

* **Asymmetric families persist, and in dimension four they are the rule.** About 80% of the
  solutions are of duplication type and all but a vanishing number have no dihedral symmetry
  (in dimension three, at `n = 64`: P 28,320, M 2,520, D 420, T 3,360 with a vertex at 1, so the
  asymmetric family is about a tenth).
* The solution set has codimension four: for a fixed generic secant `{a, b}` the count grows like
  `n^2` (`82, 756, 3604, 15444`; successive ratios 9.2, 4.8, 4.3), i.e. two free parameters among
  six; at `b = -a` three (ratios 21, 11.7, 9.5).
* Mechanisms appear that the dimension-three families do not use: besides "one duplication on
  each side" (profile `((1,0,0),(1,0,0))`, the T mechanism) the most frequent profile at
  `n = 16, 32, 64` is `((1,1,1),(2,0,0))`, a difference divisible by exactly 4 (four odd classes)
  and two odd ones against three differences divisible by exactly 2; and the profiles
  `((s,s,1),(s+1,0,0))` occur for `s = 2, 3` at `n = 32` and `s = 2, 3, 4` at `n = 64`, so the
  number of profile types grows with `nu` (`_out_s16_l18_dim4_profiles.txt`). Profiles vary inside a family, so this is not yet a
  classification.
* Two explicit members, proved as identities valid in every field
  (`_S16L18DimFourDoubling.lean`): `a = 1, b = t`,
  `J_1 = {t^2, -t^2, t^-3}`, `J_2 = {t^5, t^6, -t^-2}`; and
  `J_1 = {t^2, t^-4, t^-1}`, `J_2 = {t^6, -t^-2, t^-2}`. Both are of duplication type and have no
  dihedral symmetry.

Not done: a uniform-in-`n` classification for `(3,3,2)` (the laminar-coset matching problem is
well defined but was not implemented).

### 1.6 Dimension four, list size three: pattern `(3,3,3,3)` (round 3)

For `RS_4` and list size 3 (order-4 higher MDS), the only pattern with all sets of size at most
`k - 1 = 3` is `(3,3,3,3)`: four pairwise disjoint triples fail iff the four planes through them on
the twisted cubic share a point, iff the four monic split cubics are linearly dependent, iff the
`4 x 4` determinant of the rows `(1, e1, e2, e3)` vanishes (up to 216 monomials, so the additive
matching engine is out of reach). For comparison, in dimension three the analogous four-chord
concurrence is excluded outside the dihedral families by IL_3 (kernel-checked), so there T does
**not** persist.

*Exact census* (`s16_l18_dim4_3333.c`, a C twin of the round-2 Python probe; identical output at
`n = 16`; exact by a norm bound with five 31-bit primes; "marked" = one triple contains `zeta^0`,
which is `12/n` of all quadruples):

| class (support of the common hyperplane `alpha e1 + beta e2 + gamma e3 = delta`) | `n = 16`, marked | `n = 32`, marked |
|---|---:|---:|
| all quadruples | 11,808 | 42,666,096 |
| three cubics already dependent | 1,680 | 1,275,120 |
| `cd`: four equal products (the analogue of P) | 4,308 | 38,138,124 |
| `ab`: `alpha e1 + beta e2 = 0` | 60 | 24,948 |
| `abcd`: generic hyperplane | 5,760 | 3,227,904 |
| `abcd` with a dihedral symmetry | 48 | 480 |

*Orbit census* (`s16_l18_dim4_3333_orbits.py`; the condition is invariant under `x -> zeta^c x^u`,
`u` odd, a group of order `n^2/2`): class `abcd` has **69 orbits at `n = 16`** (51 with trivial
stabiliser) and **18,494 orbits at `n = 32`** (15,170 with trivial stabiliser); class `ab` 2 and
208; dependent-triple class 23 and 7,320.

*Families* (`s16_l18_dim4_3333_family.c`: all directions `v in {0,1,2}^12` with
`det(zeta^{e_i} s^{v_i}) = 0` identically in `s`, decided exactly as a degree-12 polynomial; then
`s16_l18_dim4_3333_uniform.py`: two directions and a base point of the form
`l0 + l1 v1 + l2 v2 + (n/m) k`, giving a family `c w^{k_i} S^{v1_i} U^{v2_i}` with `w` a primitive
`m`-th root of unity, `m in {2, 4, 8}`, checked as an exact polynomial identity):

* `n = 16`: of the 51 trivial-stabiliser `abcd` orbits, 38 lie on an exact one-parameter family
  (all 18 with stabiliser 2 do as well); 32 of the 69 orbits lie on a two-parameter family with
  coefficients in `mu_4`, none with coefficients `+-1` only.
* `n = 32`, 600 random trivial-stabiliser `abcd` orbits: 276 lie on a one-parameter family with a
  direction in the box; of these, 52 lie on a two-parameter family found by the search (15 with
  coefficients in `mu_4`, 37 needing `mu_8`). The other 324 have no direction in `{0,1,2}^12`;
  whether they are isolated torsion points or lie on families with larger steps was not decided.
* One family is kernel-checked (`cubicDet_family`, Section 1.1(d)):
  `{S U^2, i U^2, -S}, {-U, i S^2 U, U}, {-S U^2, S, i}, {-S U, S U, i U}` times any `c`. On
  `mu_{2^nu}` it gives 16, 368, 2608 parameter pairs `(S, U)` with twelve distinct points at
  `n = 16, 32, 64`, of which 16, 352, 2240 give a configuration fixed by no `x -> zeta^c x^u`
  (`u` odd), none with a dependent triple or four equal products
  (`s16_l18_dim4_3333_family_check.py`).

**Answer to "do asymmetric families like T persist?"** Yes, in dimension four for both list
size 2 (Section 1.5) and list size 3 (this section), and there they are the rule rather than the
exception: at `n = 32`, 15,170 of the 18,494 generic-class orbits have trivial stabiliser under
rotations, reflections and Galois automorphisms together, and explicit asymmetric two-parameter
families exist (one kernel-checked as an identity). Unlike T they need `i` (or `zeta_8`) among the
coefficients in every family found: no family with coefficients `+-1` turned up. In dimension
three the list-size-3 analogue is ruled out by IL_3. This is a fixed-dimension statement (`k = 4`)
about failures of a genericity property; it bounds no list.

Not done: a classification of `(3,3,3,3)` (uniform cosets), `n = 64`, and the 324 sampled `n = 32`
orbits without a found direction.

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
| 2612.07795 Feneux-Neri-Santonastaso, MDS(3) from conic lifts | `[n,3]` code is MDS(3) iff no three disjoint secants concurrent; lift `y + theta/y` with `theta` cubic | `IsHigherMDS`, `reedSolomonFrame` (`HigherOrderMDS*.lean`); three-split pencils; `list-inverse` Lemma 3.3 | formalised Lemma 2.6 and the failure direction; classified all failures on `mu_{2^nu}`; isolated the lift mechanism; exact probes on `mu_n`, norm-one group, Dickson domains | Theorems A, B (kernel-checked in round 2); Lean files; Section 3 |
| math/9508209 Poonen-Rubinstein, diagonals of a regular polygon (prior art, read in round 2) | all interior three-diagonal concurrences via vanishing sums of roots of unity; at most 3 diagonals through an interior non-central point for `n` even, `6` not dividing `n` | the survey's IL_3; family T | compared statement by statement | Section 1.2: interior parts of Theorems A, B and family T are theirs; cited in both Lean docstrings and the survey note |
| 2206.05256 BGM; 2304.01403 GZ (not retrievable, known from AGL's account); 2304.09445 AGL | higher-order MDS <=> optimal list decoding; RIM; weak partition connectivity; GM-MDS | SYZ36-46, SYZ60, `GMMDS/`, `AGL24GMMDSInterface` | dictionary for three codewords | Section 2; `weaklyPartitionConnected3_iff`; the uniform statement on `mu_n` was already refuted in-tree |
| 2304.09445 AGL, Theorem 1.1 (`q >= n + k 2^{10L/eps}`) | random puncturing reaches capacity with linear alphabet | none | sampling transfer: a bad ball of the full code survives restriction to a random subset, so a random-puncturing theorem with pool `mu_N` would bound lists of the full code | refuted as a route, Section 7 item 3 |
| 2612.18372 Zullo, random puncturings of MRD codes | Schwartz-Zippel on an exponentially thin structured set (q-system) by additive polarisation | none (rank metric) | triage only: the Hamming analogue on the grid `mu_n^m` is ordinary Schwartz-Zippel, and it feeds the same sampling transfer | no new handle; same obstruction as above |
| 2612.22790 Couvreur-Tanisali-Zemor, inverse theorems for small Schur squares | `dim C^2 = 2 dim C` forces Reed-Solomon / elliptic structure | Schur-product material elsewhere in the repo | triage only | not hypergraph machinery; not pursued in this lane |
| 2610.31922 (cited by 2612.07795) | deterministic RS beyond Johnson | - | not fetched | open |

## 7. Refuted routes

1. **"Singular implies symmetric" (equivariant imbalance).** Conjecture: every order-3 failure on
   `mu_n` is stabilised by a nontrivial dihedral element, so failures could be enumerated by
   isotypic components. True for P, D, M and for the coset family. Refuted by family T: its generic
   member has trivial stabiliser (`n = 16`: 96 of the 498 marked triples are in T only). This was
   already visible in Poonen-Rubinstein's Figure 3. In dimension four the asymmetric solutions are
   the large majority (Section 1.5).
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
6. **A transfer threshold that reaches production size.** The largest prime at which the
   classification (resp. IL_3) fails grows like `2^(0.5 n)` on the exact data for `n = 16, 32, 64`
   and the norms are of size `2.5^n`; a statement "for all `p` above an explicit bound" cannot say
   anything at `n = 2^30` for a 256-bit prime (Section 1.4).
7. **Almost-all-primes IL_3 at `n = 2^30`, 158-bit primes, by the first moment.** Short by a
   factor about `2^17`; only the sub-case "characteristic-0 triple plus an accidental fourth
   chord" is controlled (proportion about `2^-10`) (Section 1.4).
8. **The additive matching engine in dimension four.** The `(3,3,2)` determinant has 128
   monomials; perfect matchings are out of reach. The multiplicative form (Section 1.5) is the
   usable one.

## 8. Open leads, ranked

1. **Formalise Theorem R1 and Corollary R1 of the list-inverse survey on top of the kernel-checked
   IL_3.** That is what would turn the `c = 3` thresholds (rate 1/2 from `n >= 64`, ..., rate 1/16
   from `n >= 32768`, agreement `k + 1`, characteristic 0) into Lean facts. The inputs are the
   survey's Lemmas 3.1, 3.2, 3.6, 3.7 (field-independent algebra) and exact class counts
   (Ramanujan sums); IL_3 is now available as `card_chords_le_three_charZero`, and the local step
   in the survey's own terms as `card_rawMembers_le_three` (round 3). What remains is Lemma 3.2
   (partial fractions: an exact member's `R = T \ {x,y}` is of involution type, with the c/x and
   -x pairs characterised by `mu_T`), Lemmas 3.6-3.7 (level sets of `mu_T` versus anchors), the
   double count, and the class counts. The result would still be a statement at agreement `k + 1`
   only.
2. **Uniform classification in dimension four.** Implement the laminar-coset matching engine for
   the `(3,3,2)` binomial (Section 1.5) and decide whether the solution set is a finite union of
   cosets uniform in `n`, as in dimension three, or whether new families keep appearing with `nu`
   (the profile data leave this open). For `(3,3,3,3)` (Section 1.6) the orbit count jumps from 69
   to 18,494 between `n = 16` and `32`; deciding whether the 54% of sampled `n = 32` orbits without
   a small direction are isolated needs either `n = 64` (out of reach of the present enumeration)
   or a direction search in a larger box.
3. **Almost all primes, second moment.** Section 1.4 shows the first moment is short by `2^17` at
   production size for this problem. If lane 20 obtains a second-moment or large-sieve bound for
   linear forms in roots of unity, the twelve-term determinants here are a small, explicit test
   family with exact data at `n = 16, 32, 64` to calibrate against.
4. **General `n`.** For `n` not a power of 2 the pairing lemma fails; Poonen-Rubinstein did the
   interior case for all `n` with the Conway-Jones / Lam-Leung minimal relations. The exterior
   case and the coset formulation for general `n` would follow the same route.
5. **Does a fold-free family exist at constant rate?** Section 4 shows the known constant-rate
   order-3 failure is fold-induced. Whether `mu_n` has a constant-rate order-3 failure that does
   not come from a fold map is not known; the dimension-four data (codimension four, mostly
   asymmetric) suggest looking at how the codimension grows with `k`.
6. **Why so few norms?** The `10^7` Galois classes of triples at `n = 64` have 11,940 distinct
   norms, and the largest norm is exactly the square of the one at `n = 32`. An explanation
   (the determinant is a binomial in differences, i.e. a cyclotomic unit times `1 - u` for a
   ratio `u` of six differences) might give a far better bound on the number of bad primes than
   the first moment.

## 9. Files

* Lean (all leaves; none is imported by an aggregate file):
  `ArkLib/Research/ProximityGap/Frontier/_S16L18InvolutionLemmaThree.lean` (round 2, IL_3),
  `.../_S16L18PolygonInvolution.lean` (round 1; docstring updated in round 2),
  `.../_S16L18DimFourDoubling.lean` (round 2), `.../_S16L18DimFourListThree.lean` (round 3);
  `_S16L18InvolutionLemmaThree.lean` gained Section 11 (`functional_quadratic`,
  `card_rawMembers_le_three`) in round 3.
  `./scripts/lake-locked.sh build` of the three modules completed successfully.
* Probes (all under `scripts/probes/`, outputs `_out_<name>.txt`), round 1:
  `s16_l18_torsion_lib.py` (Smith normal form, uniform cosets),
  `s16_l18_polygon_concurrency.py` (classification, IL_3),
  `s16_l18_families_n64.py` (independent check at 64),
  `s16_l18_census_match.py` (reproduces the in-repo `mu_32` census),
  `s16_l18_mds3_psweep.py` (`sweep`, `dense`, `char0` modes),
  `s16_l18_mds3_normone.py`, `s16_l18_conic_lift.py`, `s16_l18_fold_family.py`.
  Round 2:
  `s16_l18_il3_prover_proto.py` (Python twin of the Lean prover; coset data in
  `_out_s16_l18_il3_cosets.json`),
  `s16_l18_bad_primes.py` (`n = 16, 32`; outputs `_out_s16_l18_bad_primes_n16.txt`, `_n32.txt`),
  `s16_l18_bad_primes_n64.py` (needs PARI/GP for factoring; output `_out_s16_l18_bad_primes_n64.txt`),
  `s16_l18_oeis_a146212.py`,
  `s16_l18_dim4_332.py`, `s16_l18_dim4_profiles.py`, `s16_l18_dim4_3333.py` (`n = 16`).
  Round 3: `s16_l18_dim4_3333.c` (census; outputs `_out_s16_l18_dim4_3333_c_n16.txt`,
  `_out_s16_l18_dim4_3333_n32.txt`), `s16_l18_dim4_3333_orbits.py` (`_out_..._orbits.txt`),
  `s16_l18_dim4_3333_family.c` and `s16_l18_dim4_3333_uniform.py`
  (`_out_..._family_n16.txt`, `_out_..._family_n32.txt`), `s16_l18_dim4_3333_family_check.py`
  (`_out_..._family_check.txt`). The round-2 Python run at `n = 32` was stopped (it would have
  taken about four hours) and replaced by the C twin (16 minutes).
* Edited existing file (one, at the integrator's request): a dated update paragraph in
  `docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md`, Computation 3.5
  (round 3 added one sentence on `card_rawMembers_le_three`).
* Commits on `claude/pp1216-l18-hypergraph-mds-roots-of-unity`: round 1 `fed208c607`, `2261a1b446`,
  `5fbbdc1e6e`, `9af256070d`; round 2 `6d3a1b0b5b` (IL_3 Lean file, exact bad primes at 16 and 32)
  and the commits after it (dimension four, `n = 64`, this report); round 3 `4bc7f13705` (round-2
  report and outputs), `8a96c12b4a` (`card_rawMembers_le_three`, prior-art precision for exterior
  members), `5205457c54` (`(3,3,3,3)` census and `cubicDet_family`), and the commit carrying this
  line.
* Papers were read outside the checkout (`~/papers-l18`).
