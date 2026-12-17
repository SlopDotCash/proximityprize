# Swarm lane 15 (wild-padic): running log

Lane goal: test whether p-adic lifting, Frobenius lifts, Stickelberger / Gross-Koblitz,
deformation of covers, or the function-field analogue sees what norm size, point counting and
characteristic-free identities cannot at the transfer wall for split pencils. Evidence labels:
[L] Lean, [P] written proof, [C] computation, [H] heuristic. Nothing in this log is a closure of a
prize statement.

## State (2026-12-17)

Result note: [wild-padic-lifting.md](wild-padic-lifting.md). Probes and outputs:
`scripts/probes/wild_padic/`. All five seeds have a recorded negative verdict.

| Seed | Verdict | Evidence |
|---|---|---|
| (a) Teichmuller lift, Hensel, Jacobian rank | Dead. The configuration scheme at a triple is `Spec Z_p/p^depth`; the Jacobian has full rank at every pencil; accidents are non-flat points, not singular ones. Depth is 1 at all eight certificates and at all but 24,384 of 18.5 million census accidents; depth 2 occurs and is an independent condition (Fermat-quotient type), not a step toward characteristic 0. | [P] Propositions 1, 2; [C] `depth_probe.py` |
| (b) Stickelberger / Gross-Koblitz | Dead as stated. `1 - zeta^j` are units above `p`; Gauss sums enter only through the root counter `R(a) = n - n sum_{n|j} [X^j] f_a^{p-1}`, a degree `p - 1` identity equivalent to point counting. | [P] Proposition 3; [C] `root_counter.py` |
| (c) Deformation / Hurwitz space | Dead. Accident covers are simply branched over `2d - 2` points, unramified at 0 and infinity: general points of a Hurwitz space of dimension `2d - 5`. Nothing rigid. | [C] `branch_probe.py` |
| (d) Carlitz analogue over `F_2[t]` | Same wall. Norm band `deg P <= 2^{nu-1}(2d - 1)` proved; below it the census follows the first moment after free coincidences (equal sums; 15 quotient pullbacks). ABC and RH do not supply the missing input. | [P] Proposition 4; [C] `carlitz_census.py` |
| (e) Frobenius lift / p-derivation | Folded into (a): `x -> x^p` fixes `mu_n(Z_p)` pointwise, so the jet conditions are Proposition 2. | [P] |

## What died and why (do not repeat)

- "Accidents are singular points of the configuration scheme": false, see Proposition 1.
- "Depth at least 2 forces a characteristic-0 pencil": false. `(n, p, g) = (64, 193, 125)`,
  `A = {0, 1}`, `B = {2, 17}`, `C = {36, 46}` has depth exactly 2.
- "The Carlitz analogue shows excess accidents": the raw census does (degree 3 and 4 accidents at
  every degree of `P` up to 13 where the naive first moment is below 2), but all of the excess is
  equal-sum triples (one condition fewer) and quotient pullbacks. After that correction the
  counts match the first moment.
- Equal-product triples on `mu_n` are the multiplicative analogue of equal-sum triples. This is
  the known "Case II" family; `equal_product_classes.py` reproduces the Case II column of the
  separating-inputs survey exactly. Not new.
- An apparent absence of depth-2 accidents at `(16, 2)` and `(32, 2)` is not a rigidity
  phenomenon: at `(64, 2)` there are 24,320 of them.

## For other lanes

- Lane 03 / 09 (transfer): the Teichmuller depth is a cheap exact invariant of any `F_p`
  configuration (`depth_data` in `depth_probe.py`); it is 1 for every accident certificate in
  tree. It cannot be used as a criterion, but it is a fast filter for "is this configuration
  from characteristic 0" that needs only arithmetic modulo `p^2`: depth 1 proves an accident.
- The root counter of Proposition 3 gives the number of roots of any pencil member in `mu_n` as
  one coefficient extraction modulo `X^n - 1`; it is exact and cheap for small `p`.

## Live / next

Most promising untested item: the `p`-adic variation of the root counter along a family rather
than at a point. `R(a)` is the reduction of the unit-root part of a Dwork-type family; the
question is whether the congruences between `f^{p-1}` and `f^{(p-1)/2}` data on `mu_n` and
`mu_{n/2}` (the tower step `x -> x^2`) constrain the number of `a` with `R(a) = d`. First test:
compute `R(a)` for all `a` on `mu_32` and its square-root tower at `p = 193, 257, 353` and look
for a relation between the split parameters at levels `n` and `n/2` that fails for accidents.

## Second session (2026-12-17, later)

### Digit rigidity at generalized Fermat primes [P, C]

Note: [digit-rigidity-generalized-fermat.md](digit-rigidity-generalized-fermat.md). Probes:
`scripts/probes/wild_padic/digit_rigidity.py`, `integer_avatar_search.py`.

- Carry lemma: in `Z[X]/(X^m + 1)`, `|(X^u - g) b|_inf >= (g - 1)|b|_inf + 1` for `u` odd, `g >= 2`.
  At `p = g^(n/2) + 1` prime the degree-one primes are `(X^u - g)`, so an element of `z` of them
  has a coefficient at least `z + 1` (`g = 2`) or `((g-1)^(z+1) - 1)/(g - 2)` (`g >= 3`). This is
  the Step B maximum-norm statement with an absolute constant, against the norm band's
  `z > log(4m)/(2 log g)`. Exact counts at `p = 257, 1297, 65537` agree, including the closed
  form `Q_m - 2` for vectors in `{-2..2}^m` at `2^m + 1`.
- Scope: every such prime is at least `2^(n/2) + 1`. Nothing is proved for a prime of the
  sponsor's size, and nothing for pencils (their minors have large coefficients).
- Dual certificate at a general prime (Proposition 5): Step B for an exponent set `J` follows from
  one sequence `t_i = sum_{j in J} c_j h^(-ij)` with `sum_i |t_i| < p/2` in least residues. Counting
  says such a sequence exists only inside the norm band, so this restates the wall in dual form;
  it is the form in which a special prime could be recognised.
- Died: "a prime with a small integer in `mu_n` has rational split pencils on `+- g^e`". Every
  pencil of degree 2 found over `Q` on `+- 2^e`, `+- 3^e` (`e < 12`) is an identity in `g`, hence
  characteristic 0; there is none of degree 3 for `e < 8`.
- Died: primes that merely divide `g^m + 1` (641, 193 at `m = 16`): counts follow the first
  moment, no rigidity.

### Paper triage

arXiv 2511.04135 (Yuan-Zhu, list decoding over Galois rings; text in `~/papers` on the box, not
in the tree). It runs Guruswami-Sudan over `GR(p^a, l)` and lifts candidates through the
quotients `GR(p^t, l)`, keeping the Johnson list bound `n^2` at each level; the folded-RS part
concerns a different code. It contains no statement beyond the Johnson radius for plain RS and
no lifting criterion for configurations. Not usable for the transfer wall or for any endpoint.

- Added (Lemma 6, Corollary 7 of the digit note): the same carry argument for primes
  `g^(2m) - g^m + 1`, whose degree-one primes at level `2m` are `(X^{2u} + g X^u + g^2)`. For
  `g = 2`, `m = 32` this is the Goldilocks prime: a subset of `mu_64` there has a vanishing odd
  power sum only if it is a union of antipodal pairs [P]. AM-GM covers folded weight at most 15.
- Lean [L]: `ProximityGap.DigitRigidity.digit_rigidity`
  (`ArkLib/Research/ProximityGap/Frontier/DigitRigidityCarry.lean`) kernel-checks the carry lemma
  and its iteration for antiperiodic integer sequences. The ideal-theoretic corollaries are
  written proofs only.
