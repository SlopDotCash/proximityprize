STATUS: EXHAUSTED

# Lane 12 (power-maps-spectra): report

Branch `claude/pp1216-l12-power-maps-spectra`. Evidence labels: [L] kernel-checked Lean in this
tree, [C] exact computation with script and recorded output under `scripts/probes/`, [P-ext]
claim of an external paper that was not checked here. Nothing below closes a prize statement.
`PhiWindowInjective` at production is a rung-2 (four-term) statement about `mu_{2^30}`; it does
not give `delta*`, an MCA threshold or a list threshold.

## Summary

1. [C] `PhiWindowInjective g 2^30` holds at the G139 certificate prime and at **both designated
   prize primes**: the full half-window tables (536,870,912 values each) were computed exactly,
   sorted, and have `collision_count = 0`. At the G139 prime the image hash is byte-identical to
   the archived external one (`47e60af0...bbc6a`), whose data files were never in the repository,
   so that claim is now independently reproduced. At the two prize primes no Phi table existed
   before. Output: `scripts/probes/_out_s16_l12_phi_window.txt`.
2. [L] `_S16L12PrizePrimePhiSidon.lean`: for each of the three moduli, `PhiWindowInjective` is
   equivalent to `additiveEnergy (nthRootsFinset n 1) = 3 n^2 - 3 n`, is independent of the
   chosen generator, and (conditionally on it) the normalized rung-2 accident set is empty. The
   Lean theorems are equivalences and conditionals; item 1 is a computation, not a kernel proof.
3. [C] The exact-spectrum toolkit of 2611.26174 does **not** decide injectivity at production.
   What transfers exactly is the power-sum identity
   `sum_{t in mu_n} (1 - t)^{nk} = n * sum_i C(nk, ni)`, which fixes the first two moments of
   the Phi table independently of the field. Both moments match at all three moduli
   (`_out_s16_l12_phi_moments.txt`), an independent arithmetic check of item 1.
4. [C] Exact classification of the primes where four-term relations (rung 2, `A_n`) and
   weight-{1,3} spectrum collisions (`E_n`) occur on `mu_n`, for `n = 16, 32, 64`, by norms of
   difference vectors with full factorization, cross-checked by brute force:

   | n | `A_n` (PhiWindowInjective fails) | max `A_n` | `E_n` (weight-{1,3} collides) | max `E_n` |
   |---|---|---|---|---|
   | 16 | 6 primes | 337 | 34 primes | 4049 |
   | 32 | 37 primes | 21523361 | 1009 primes | 14394433 |
   | 64 | 188 primes | 926510094425921 | 24458 primes | 2019560579892929 |

   The order-32 and order-64 sets are new; in-tree order 32 had only a census up to 200000
   (reproduced exactly: 532 of 1073 primes in (4512, 200000] injective). Output:
   `scripts/probes/_out_s16_l12_spectrum_exceptional_primes.txt`.
5. [L] `_S16L12Order16SpectrumExactBoundary.lean`: the order-sixteen weight-{1,3} spectrum map is
   injective at a prime `p = 1 (mod 16)` if and only if `p` is not one of 34 explicit primes
   (largest 4049). Unconditional and two-sided; the order-eight analogue (`_G330`, one prime) was
   the previous in-tree rung, and order sixteen was known only by probe.

## Per-paper table

| Paper | Idea | In-repo object | What was tried | Outcome |
|---|---|---|---|---|
| 2611.26174 exact differential spectra via factorial moments, intersections of injective images | Count collisions of a map through moments of the multiplicities; images of injective blocks | `PhiWindowInjective`, `SidonModNeg (rootsFinset g n)`, `additiveEnergy` (`_G139ArithmeticCertificate.lean`, `_G139PhiInjectiveSidonBridge.lean`, `AdditiveEnergyCharacterization.lean`) | Wrote Phi as a value-set statement: the blocks `u -> (1 - t) u`, `t in mu_n \ {1}`, are injective with images the cosets `(1 - t) mu_n`, labelled by `Phi(t) = (1 - t)^n`; injectivity on the half window is "these cosets are pairwise distinct up to `t <-> 1/t`", equivalently every nonzero difference of `mu_n` has at most two representations. Derived the moment identity and tested it. | [C] Moment identity holds and is field independent; first two moments verified at production (`s16_l12_phi_moments.c`, commit `2fa669c054`). The toolkit does not decide injectivity: deciding needs all `n/2` moments, i.e. the discriminant of a degree-`2^29` integer polynomial, and the point-count form is a Fermat-type variety of degree `(p-1)/n ~ 2^128` where the Weil error exceeds the main term. The decision was made by direct computation instead (commit `5cb07cfa58`). |
| 2611.31199 differentially 3-uniform power maps | Differential uniformity of `x^d` over `F_{p^2}`, `F_{p^3}` via explicit root counts | none (repo fields are prime fields; `mu_n` is a subgroup, not the image of a low-uniformity power map) | Looked for a reformulation of Sidon-mod-negation of `mu_n` as differential uniformity of `x -> x^m`, `m = (p-1)/n`: the difference equation `(x+a)^m - x^m = b` has degree `~ 2^128`. | No transferable mechanism; the paper's counts depend on small explicit exponents. [P-ext] not checked. |
| 2612.21297 permutation Dickson polynomials of the second kind | Permutation criterion via residues mod `p - 1`, `p + 1` (Hermite criterion on power sums) | Chebyshev form of Phi: `Phi(r) = (-1)^r (c_r - 2)^{n/2}`, `c_r = g^r + g^{-r} = D_r(c_1)` | Tested whether a Hermite-type power-sum criterion decides injectivity on the half window. | Refuted as a route: Hermite's criterion characterises permutations of the whole field, not injectivity on a subset of size `n/2`; the subset version is exactly the full moment sequence of item 3. |
| 2607.09669 Frobenius collision obstructions | Functional identities for additive maps force `p^i + p^j = n + 1 (mod q - 1)` | none over prime fields (Frobenius is trivial on `F_p`) | Checked for a prime-field shadow of the pairing condition. | None found; the obstruction lives in proper extensions. [P-ext] not checked. |
| 2610.08012 triorthogonality as a sumset condition on the spectral support | For cyclic codes, sums of triple products vanish iff `0` is not in `3S` | Character orthogonality on `mu_n` (`sum_{x in mu_n} x^j = n [n | j]`), RS Schur products | Compared with the repo's triple-product conditions for RS on `mu_n`. | No new identity. For RS on `mu_n` the spectral support is an interval `[0, k)`, `0` is always in every sumset, and the criterion is the orthogonality relation the repo already uses (it is also the one behind the moment identity). The paper's content is in unions of nontrivial cyclotomic cosets, which do not occur when `p = 1 (mod n)`. |
| 2611.29718 | Embeddings of unary maps / cellular automata | none | Read abstract and statements. | Irrelevant to this lane. |

## What is proved, computed, and how to reproduce

### Phi half-window tables [C]

`scripts/probes/s16_l12_phi_window.c` (3-limb Montgomery arithmetic, bucket sort, canonical JSON
image stream). Validated against three archived rows of `_out_g139_phi_certificate.txt`
(n = 64, 512, 2^20: same collisions, same hashes).

| modulus | collision_count | image sha256 |
|---|---|---|
| G139 prime `2^30 (2^128 + 263) + 1` | 0 | `47e60af06c23828d8b4353255b0dca55a4f8b7580692778ec03f6f3f8fabbc6a` (equals the archived external hash) |
| first prize prime (`PrizeShapePrimeP30`) | 0 | `9d76b8f5b1337e87329f65cd86fa1ce5d4088d73de814c4bf6a98e7b919c3bf0` |
| second prize prime (`PrizeShapePrimeP30Second`) | 0 | `50a63e014e22ed7dd597df57b603760768f3f820f953a3f65785684f1456dec3` |

About 10 minutes each on 4 cores, with about 17 GB of scratch disk and modest memory. The program
checks that the generator has order exactly `n`; primality of the moduli is kernel-checked
in-tree. Heuristically the expected number of collisions is about `(n^2 / 8) / ((p - 1)/n) ~ 2^-71`, so
`collision_count = 0` is the expected outcome; the computation confirms it.

### Lean bridge [L], `ArkLib/Research/ProximityGap/Frontier/_S16L12PrizePrimePhiSidon.lean`

Commits `5cb07cfa58`, `a9c4874e85`. All theorems depend on `[propext, Classical.choice,
Quot.sound]` only.

- `phiWindowInjective_iff_additiveEnergy_eq` (unconditional): for a primitive `n`-th root `g`,
  `n` even, `2 != 0`: `PhiWindowInjective g n <-> additiveEnergy (nthRootsFinset n 1) = 3 n^2 - 3 n`.
- `phiWindowInjective_congr` (unconditional): the statement does not depend on the generator.
- `First.phiWindowInjective_iff`, `Second.phiWindowInjective_iff`, `G139.phiWindowInjective_iff`
  (unconditional equivalences at the three moduli).
- `First/Second.additiveEnergy_eq_of_phiWindowInjective`,
  `First/Second.accidents_card_eq_zero_of_phiWindowInjective` (**conditional** on
  `PhiWindowInjective`, which is supplied only by the computation above).

Why the hypothesis is not discharged in Lean: a kernel proof of injectivity at `n = 2^30` needs a
sorting certificate of about 1.8 GB (`log2((2^29)!)` bits) and about `4 * 10^10` kernel modular
multiplications. `native_decide` is not axiom-clean.

### Exceptional-prime classification on `mu_16`, `mu_32`, `mu_64` [C]

`scripts/probes/s16_l12_spectrum_exceptional_primes.py`, commit `5287354243`. For `n = 2h` and a
signed relation `delta in Z^h`, `p = 1 (mod n)` has an order-`n` element `g` with
`delta(g) = 0` iff `p | N(delta) = Res(delta, x^h + 1)`, and `0 < N(delta) <= (|delta|_2^2)^{h/2}`.
The script enumerates all difference vectors up to sign and negacyclic shift, computes norms by
the antipodal-squaring ladder (int64, spot-checked against exact integers), factors every
distinct norm completely, and keeps the primes `= 1 (mod n)`.

- `A_n`: all `delta` of `l1` norm 2 or 4. Includes `3 e_i +- e_j` (that is, `3 in mu_n`), which
  is a Sidon failure but not a weight-{1,3} difference; hence `A_n` is not a subset of `E_n` in
  general (`21523361 = (3^16 + 1)/2` is in `A_32`, not in `E_32`).
- `E_n`: all `delta` in `{-2..2}^h` of `l1` norm 2, 4 or 6 (checked equal to the difference set
  of the 464 data at `h = 8`).
- Checks: every member of `A_n` fails `PhiWindowInjective` directly; brute-force Sidon and
  spectrum scans of every prime `= 1 (mod n)` up to 200000 agree with `A_n` and `E_n`; the 8
  largest members of `E_32` collide and the next 8 primes above the maximum do not; the `h = 8`
  set equals the 34 primes of `probe_order16_weight13_spectrum.py`; the G334 engine primes
  37217, 50177, 156353, 194977 and 65537 are in `A_32`.
- Consequence for the prize primes: both are larger than `max A_64` and `max E_64`, so on the
  subgroups of order at most 64 there is no four-term relation and no weight-{1,3} collision.
  For four-term relations this is weaker than item 1 (which covers order `2^30`); for six-term
  weight-{1,3} relations it is the only exact statement available, and it stops at order 64.
- The norm bound `10^{h/2}` (four-term) is below a 160-bit prime only for `h <= 95`, i.e.
  `n <= 128` in the 2-power tower. Beyond that, norm size says nothing: this is the transfer
  wall in its simplest form.

### Lean order sixteen [L], `ArkLib/Research/ProximityGap/Frontier/_S16L12Order16SpectrumExactBoundary.lean`

Commit `82faa5b1e0`. No `sorry`, no `native_decide`; the listed theorems depend on
`[propext, Classical.choice, Quot.sound]` only (`cubicEval_descend`: `[propext, Quot.sound]`;
the kernel blocks `diff_norm_dvd_k`: `[propext]`).

- `spectrumVal_injOn_of_not_mem` (unconditional): for every prime `p = 1 (mod 16)` not in
  `exceptional16` and every `g : ZMod p` with `g^8 = -1`, `spectrumVal g` is injective on
  `spectrumData 8 {1, 3}`. `spectrumVal_injOn_of_primitiveRoot` is the order-16 form.
- `spectrum_card_eq` (unconditional): at those primes the spectrum has exactly 464 values.
- `exists_collision_of_mem` (unconditional): at each of the 34 primes there is an explicit `g`
  and an explicit colliding pair.
- `exists_collision_iff` (unconditional): for a prime `p = 1 (mod 16)`, a collision exists for
  some `g` with `g^8 = -1` iff `p in exceptional16`, where `exceptional16 = [17, 97, 113, 193,
  241, 257, 337, 353, 401, 433, 449, 577, 593, 641, 673, 769, 881, 929, 977, 1153, 1217, 1249,
  1297, 1361, 1409, 1489, 1777, 2129, 2273, 2689, 2833, 3089, 4001, 4049]`.

Method: `R(x) R(-x)` is a cubic in `x^2` modulo `x^8 + 1` (`cubicEval_descend`), so the G330
quartic norm of that cubic is the norm of a degree-seven shape. A structural argument shows that
the difference of two distinct data is a vector in `{-2..2}^8` of `l1` norm 2, 4 or 6
(`sigData_ext`, `weight_eq`, `coord`, `sum_good`, `digits_of`); eight kernel blocks check that
every such vector (up to sign, 10,312 of them) has absolute norm dividing an explicit `L16`,
whose prime divisors `= 1 (mod 16)` are exactly the 34 primes. Norms are evaluated on pairs of
naturals because the kernel computes `Nat` natively and `Int` slowly.

Cost: about 4 to 5 CPU-minutes to check and about 4 GB of memory at peak (measured on a loaded
box). The file is a leaf; nothing imports it. `L16`, its support and the witnesses come from
`scripts/probes/s16_l12_order16_lean_certificate.py --lean` (commit `5287354243`).

Scope: order sixteen, weights {1, 3}. It says nothing about `mu_{2^30}`, `delta*` or any
threshold. At order 32 the same method would need about `1.9 * 10^6` kernel norm evaluations
(roughly 180 times the cost here) and a 1009-prime exceptional list; not attempted.

## Refuted or closed routes

1. Deciding production `PhiWindowInjective` by point counting: the collision variety has degree
   `~ 2^128`; Weil-type errors exceed the main term. Not usable.
2. Deciding it by moments / Hermite-type criteria: needs all `n/2` power sums; only two are
   computable. The identity is still useful as a checksum.
3. Kernel proof at `n = 2^30`: infeasible by size (estimate above).
4. Using `E_2 = 3 n^2 - 3 n` for Gauss-period bounds: the fourth-moment bound gives
   `|S| <= (3 n p)^{1/4}`, which exceeds `n` for `n = 2^30 < p^{1/4}`. No analytic gain.
5. A first Lean design for order sixteen that evaluated integer norms of all `464 * 463` pairs in
   the kernel: about 13 ms per pair with `Int` arithmetic, 6.5 ms with pairs of naturals, over
   8 GB of memory. Replaced by the structural reduction to 10,312 difference vectors. Side
   finding: at `h = 8`, elaborating `Finset.mem_coe.mp` or `Finset.mem_sigma.mp` against
   `spectrumData 8 {1,3}` makes the unifier evaluate the data set and hit the recursion limit
   (it only works at `h = 4` by brute force); keep `h` and `A` as variables until unpacked.
6. Triorthogonality sumset criterion as a new identity for RS on `mu_n`: it is character
   orthogonality.

## Ranked open leads

1. **Order thirty-two in Lean** (1009 primes, largest 14394433). The exceptional set is exact at
   probe level. A kernel certificate in the style of the order-sixteen file needs about
   `1.9 * 10^6` norm evaluations, or a use of the negacyclic-shift symmetry (factor 16) plus a
   faster norm evaluator. Value: completes the "orders 16, 32" request in Lean; no bearing on
   the prize thresholds.
2. **Order 128** for `A_n` only: about 3.2 * 10^5 four-term vectors, norms up to `10^32`
   (needs multi-precision and factoring of 80 to 106 bit numbers). Would complete the range where
   norm size alone certifies a 160-bit prime.
3. **Six-term relations on `mu_{2^30}` at the prize primes** (rung 3): the analogue of item 1 for
   `l1 = 6` is a 3-sum-type collision search among about `n^3/48` sums; exact computation is out
   of reach by sorting (about `2^87` sums), and the heuristic expected number of relations up to
   scaling is about `n^5 / (12 p) ~ 2^-12`: unlikely but not negligible. No method here decides it.
4. The moment identity as a Lean lemma (`sum_{t in mu_n} (1 - t)^{nk} = n sum_i C(nk, ni)`): easy
   and reusable, not done.
