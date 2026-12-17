# p-adic lifting, deformation and the function-field analogue of the transfer wall

Status, 2026-12-17: **negative results.** No endpoint moves and no prize statement is proved.
This note tests five kinds of mathematics that the campaign record had not used against the
transfer wall for split pencils ([grand-challenge theory, Section 6](grand-challenge-theory.md)):
Teichmuller lifting and Hensel's lemma, Frobenius lifts, Stickelberger and Gross-Koblitz,
deformation of tame covers, and the Carlitz-module analogue over `F_2[t]`. Each is reduced to a
precise statement with a proof or an exact computation. None of them separates accidental
pencils from characteristic-0 pencils using only data available in `F_p`.

Evidence labels: **[P]** written proof in this note, **[C]** exact computation with the script in
[`scripts/probes/wild_padic/`](../../../scripts/probes/wild_padic/), **[H]** heuristic.

## Setting

`n = 2^nu`, `p` a prime with `p = 1 mod n`, and `mu_n` the subgroup of order `n` of `F_p^*`. A
*split pencil of degree `d`* is a triple `T = (A, B, C)` of pairwise disjoint `d`-subsets of
`mu_n` with `Z_C = alpha Z_A + (1 - alpha) Z_B` for some `alpha`, where `Z_S` is the monic
locator. Put `U = Z_B - Z_A` and `V = Z_C - Z_A`, with coefficients `U_k, V_k` for `0 <= k < d`;
the pencil condition is `V = beta U` with `beta = 1 - alpha`, equivalently the vanishing of the
minors `M_jk = U_j V_k - U_k V_j`. Every point of `mu_n(F_p)` has a unique Teichmuller lift in
`mu_n(Z_p)`, so `T` has a canonical lift, and after fixing the embedding `zeta_n -> g` the lifted
`U_k, V_k, M_jk` are the images of elements of `Z[zeta_n]`. An *accident* is a pencil in `F_p`
whose lift is not a pencil over `Q(zeta_n)`.

**Definition.** The *depth* of `T` at `p` is the largest `m` such that the lifted locators satisfy
`V = beta U mod p^m` for some `beta` in `Z/p^m`; it is infinite exactly when `T` is a pencil
over `Q(zeta_n)`. Pencils in `F_p` are the triples of depth at least 1.

## 1. Hensel and the Jacobian criterion (seed a)

**Proposition 1 [P].** Fix `T` and let
`X_T = Spec Z_p[alpha] / (coefficients of Z_C - alpha Z_A - (1 - alpha) Z_B)` for the lifted
locators. Then `X_T` is `Spec Z_p / p^m` with `m` the depth of `T` (empty for `m = 0`, `Spec Z_p`
for `m` infinite). The scheme of all configurations (points of `mu_n^{3d}` and `alpha`) is the
disjoint union of the `X_T`. In particular:

1. the Jacobian of the `d` pencil equations together with the `3d` equations `x^n = 1`, in the
   `3d + 1` unknowns, has full column rank `3d + 1` modulo `p` at every pencil in `F_p`,
   accidental or not;
2. the accidents are exactly the points at which the configuration scheme is not flat over
   `Z_p`. They are reduced, unramified points of the special fibre.

*Proof.* `A` and `B` are disjoint, so `U` is nonzero modulo `p`; choose `t` with `U_t` a unit.
The equation in degree `t` gives `beta = V_t / U_t`, and the remaining equations become the
constants `E_k = V_k - beta U_k`, so the coordinate ring is `Z_p / (E_k)_k = Z_p / p^m'` with
`m' = min_k v_p(E_k)`. If `V = beta' U mod p^m` then `beta' = beta mod p^m` by the degree-`t`
coefficient, so `m' >= m`; the converse is immediate. Since `n` is prime to `p` and `p = 1 mod n`,
`mu_n` is a disjoint union of `n` copies of `Spec Z_p`, which gives the decomposition. For (1),
order the unknowns as the `3d` roots followed by `alpha`: the torsion rows give the diagonal
block `n x^{n-1}`, which is invertible, and the `alpha`-column of the pencil rows is `-U`, which
is nonzero modulo `p`. (2) restates the first sentence. ∎

So the proposed criterion "transfer fails exactly at singular points of the configuration scheme
modulo `p`" is vacuous: no point is singular. Uniqueness of lifts holds at every point;
existence of a lift is the whole question, and for an over-determined system unramifiedness says
nothing about existence. The pencil variety without the torsion condition is also smooth at the
accidents: the `d x (3d + 1)` Jacobian has rank `d` at all eight published certificates and at
the characteristic-0 controls [C, `depth_probe.py certs`, `outputs/depth_certs.txt`].

**Proposition 2 [P] (second-order condition).** For `F` in `Z[x_1, ..., x_r]` put
`delta F = (F(x)^p - F(x_1^p, ..., x_r^p)) / p`, a polynomial with integer coefficients. If
`x` in `mu_n(F_p)^r` satisfies `F(x) = 0` in `F_p`, then the Teichmuller lift satisfies
`F(tau x) = -p (delta F)(x) mod p^2`. Hence a pencil in `F_p` with `U_t` a unit has depth at least
2 if and only if `(delta M_tk)(x) = 0` in `F_p` for all `k`.

*Proof.* For any integer lift `y` of `x`, `tau(x) = y^p mod p^2`, so
`F(tau x) = F(y^p) = F(y)^p - p (delta F)(y) mod p^2`, and `F(y)^p` is divisible by `p^p`. ∎

This is the only content of the Frobenius lift here: because `p = 1 mod n`, the lift `x -> x^p`
fixes every point of `mu_n(Z_p)`, so the Teichmuller points are constants for the associated
`p`-derivation and the arithmetic jet conditions reduce to Proposition 2. The depth-2 locus is
cut out by `d - 1` further polynomial conditions over `F_p`, of degree `p deg M`. It is not
implied by depth 1 and does not imply infinite depth:

**Census [C]** (`depth_probe.py census`, `outputs/depth_census.txt`; exhaustive over all triples,
working precision `p^6`, characteristic-0 pencils identified exactly in `Z[x]/(x^{n/2} + 1)`).

| `(n, d)` | primes | accidents | depth exactly 2 | depth 3 or more |
|---|---|---:|---:|---:|
| (16, 2) | 25 primes up to 1297 | 7,968 | 0 | 0 |
| (16, 3) | 25 primes up to 1297 | 16,576 | 0 | 0 |
| (16, 4) | 15 primes up to 673 | 4,136 | 0 | 0 |
| (16, 5) | 11 primes up to 449 | 16 | 0 | 0 |
| (32, 2) | 14 primes up to 1409 | 354,784 | 0 | 0 |
| (32, 3) | 97 | 891,712 | 64 | 0 |
| (64, 2) | 193, 257, 449, 577, 641, 769 | 16,910,080 | 24,320 | 0 |

Examples of depth exactly 2: `(n, p, g) = (64, 193, 125)` with exponent sets `A = {0, 1}`,
`B = {2, 17}`, `C = {36, 46}`; and `(32, 97, 28)` with `A = {0, 2, 5}`, `B = {1, 27, 30}`,
`C = {14, 18, 22}`. All eight published certificates have depth exactly 1. The counts of depth 2
are of the order predicted by treating the conditions of Proposition 2 as independent with
probability `1/p` each (for `(64, 2)`: predicted 30,182, 17,021, 5,577, 3,377, 2,736, 1,901 at the
six primes, found 9,216, 7,296, 3,840, 1,920, 0, 2,048; for `(32, 3, 97)`: predicted 89, found 64),
with the granularity forced by the symmetry orbits of size up to `2n`. The same holds for
vanishing sums of four roots of unity (`sum_depth.py`: 256 sums of depth exactly 2 at
`(n, p) = (128, 257)`).

**Remark (depth and norm) [P].** If `T` is not a pencil over `Q(zeta_n)` and has depth at least
`m`, then some minor `M_jk` is a nonzero element of the `m`-th power of a degree-one prime above
`p`, so
`p^m <= |N(M_jk)| <= (8 C(d, d/2)^2)^{n/2}`. Depth is therefore bounded, but the bound at `m = 1` is
the known norm band; higher depth only divides the exponent by `m`, and the `F_p` statement
concerns `m = 1`.

**Verdict for seed (a).** Teichmuller lifting attaches to each `F_p` pencil a new invariant, its
depth, and transfer is the statement "depth at least 1 implies infinite depth" for large `p`.
There is no Hensel step: the accidents are smooth, unramified, non-flat points, their depth is
almost always exactly 1, and depth 2 is an independent condition of the same kind. The size of
`p` enters only through the norm.

## 2. Stickelberger and Gross-Koblitz (seed b)

Because `p = 1 mod n`, the prime `p` splits completely in `Q(zeta_n)`, and every `1 - zeta^j` is
a unit at the primes above `p` (its norm is a power of 2). Values of locators at roots of unity
are products of such elements, so they are `p`-adic units with no Gauss-sum structure:
Stickelberger's theorem and the Gross-Koblitz formula describe Gauss and Jacobi sums of
characters of order `n`, which have valuation 0 or 1 at each prime above `p` and unit part a
ratio of values of the `p`-adic Gamma function at multiples of `1/n`. Such sums enter the pencil
problem only through counting points with coordinates in `mu_n`. The corresponding exact
statement is the following.

**Proposition 3 [P, C].** For `f` in `F_p[X]` the number of roots of `f` in `mu_n` is the integer
in `[0, n]` congruent modulo `p` to `n - n sum_{n | j} [X^j] f^{p-1}`. For
`f_a = a Z_A + (1 - a) Z_B` this is a polynomial `R(a)` of degree at most `p - 1` in `a`, and the
pencil has a further completely split fibre exactly at the `a` with `R(a) = d`.

*Proof.* `f(x)^{p-1}` is 1 or 0 according as `f(x)` is nonzero or zero, and `sum_{x in mu_n} x^j`
is `n` or 0 according as `n` divides `j` or not. ∎

Checked for every `a` in `F_p` at all eight certificates (`root_counter.py`,
`outputs/root_counter.txt`); in each case `R(a) = d` at exactly three values of `a`.

This is the Hasse-Witt form of the split-fibre condition, and it is where "digits of
`(p - 1)/n` in base `p`" appear: the exponent `p - 1` has the single digit `p - 1`, and the
coefficients selected are those in degrees divisible by `n`. The condition has degree `p - 1` in
`a` and involves about `d (p - 1)/n` coefficients of a `(p - 1)`-st power, so it carries exactly
the information of the point count and inherits the point-counting obstruction recorded in
[the transfer point-counting survey](surveys/2026-11-28-transfer-point-counting.md) [H for the
last clause: no proof is given here that this formula cannot be exploited, only that it is not a
statement about Gamma values of bounded complexity]. No parity statement of
`TransferParityReduction` became a digit-sum statement in these experiments.

## 3. Deformation of the cover (seed c)

A pencil is a map `phi = Z_A / Z_B` of degree `d < p` from the line to itself, tamely ramified,
so it lifts to characteristic 0 with the same branch type (Grothendieck). The lift is useful
only if the cover is rigid or has few moduli.

**Computation [C]** (`branch_probe.py`, `outputs/branch_probe.txt`). At each of the eight
published certificates the discriminant `disc_X(Z_A - t Z_B)` has degree exactly `2d - 2` in `t`
and is squarefree modulo `p`, and `phi` is unramified at `0` and `infinity`. So each accidental
cover is simply branched over `2d - 2` distinct points: a general point of the Hurwitz space of
degree-`d` covers, of dimension `2d - 5` modulo automorphisms of the target (17 and 23 at
`n = 64`, 7 and 9 at `n = 32`).

**Verdict.** The lifts of an accidental pencil form a family of dimension `2d - 5` over `Z_p`
with no distinguished member, the fibre points of a lift reduce into `mu_n` but need not be
roots of unity, and the certificates have depth 1, so the canonical candidate (the Teichmuller
lift of the fibres) is not a pencil modulo `p^2`. Rigidity and field-of-moduli arguments apply to covers with
three branch points; the accidents are as far from that as the degree allows. The condition that
carries the arithmetic, that all `3d` fibre points are torsion, is not a condition on the cover.

## 4. The function-field analogue (seed d)

**Dictionary.** `Z -> A = F_2[t]`; a prime `p = 1 mod n -> ` an irreducible `P = 1 mod t^nu`;
`F_p -> F = A/P`; `mu_n -> W`, the `t^nu`-torsion of the Carlitz module `C_t(x) = t x + x^2` in
`F`, an `F_2`-subspace with `2^nu` points; `Q(zeta_n) -> L = K(Lambda_{t^nu})`, of degree
`2^{nu-1}` over `K = F_2(t)`, in which `P` splits completely. Split pencils on `W` are defined as
before.

**Proposition 4 [P] (norm band).** Let `T` be a triple of disjoint `d`-subsets of
`Lambda_{t^nu}` that is not a pencil over `L`, and let `M_jk` be a nonzero minor. If `T` reduces
to a pencil modulo a prime above `P`, then `deg P <= 2^{nu-1} (2d - j - k)`. In particular no
accident exists for `deg P > 2^{nu-1} (2d - 1)`.

*Proof.* Every torsion point `lambda` has degree at most 1 at every place above infinity: if
`deg lambda = e > 1` then `deg C_t(lambda) = 2e > e`, the degrees increase under iteration, and
`C_{t^nu}(lambda)` is nonzero. The coefficient of `X^j` in a locator is an elementary symmetric
function of degree `d - j`, so `M_jk` is integral over `A` of degree at most `2d - j - k` at each
infinite place, and `deg N_{L/K}(M_jk) <= 2^{nu-1}(2d - j - k)`. The norm is a nonzero element of
`A` divisible by `P`. ∎

This is the exact analogue of the number-field norm band, with the same loss: the field degree
`2^{nu-1}` multiplies the height.

**Census [C]** (`carlitz_census.py 4 d 13`, `outputs/carlitz_census.txt`): all pencils of degree
`d = 2, 3, 4, 5` on the 16 points of `W` for every irreducible `P = 1 mod t^4` of degree 6 to 13
(90 primes).

1. *Generic pencils.* The pencils present for every `P` are exactly the subspace type (three
   cosets of one `F_2`-subspace): 840 at `d = 2`, 140 at `d = 4`, none at `d = 3, 5`.
2. *Free coincidences.* For subsets of `W` the sum of a fibre lies in `W`, so "equal sums" is a
   combinatorial condition, and it makes the `X^{d-1}` coefficients of the three locators agree:
   one of the `d - 1` field conditions is removed. At `d = 3` every accident found at
   `deg P >= 8`, except one orbit at each of degrees 9 and 11, is of this type, and the count
   agrees with the corrected first moment (equal-sum triples divided by `|F|^{d-2}`): 32, 32,
   64, 64, 32, 32 accidents at degrees 8 to 13 against 35, 70, 61, 44, 55, 44 predicted, while
   the naive first moment falls to 1.9.
3. *Pullbacks.* Every accident of degree 4 at `deg P >= 7` is the pullback of a degree-2 pencil
   on an 8-point image under one of the 15 two-to-one maps `X -> X^2 + vX`, `v` in `W`. There is one such map for
   each line of `W`, against the single map `x -> x^2` for `mu_n`.
4. *No accident of degree 5* at any of the 90 primes.

The multiplicative counterpart of item 2 is the equal-product family: for subsets of `mu_n` the
product of a fibre lies in `mu_n`, and equal products make the constant coefficients agree.
This is the family recorded as "Case II" in
[the separating-inputs survey](surveys/2026-11-29-transfer-separating-inputs.md):
`equal_product_classes.py` reproduces its Case II column exactly from the in-tree census (467,
82, 6, 4, 3, 2, 2, 2 classes at `(32, 6)` and 1 at `(32, 7, 193)`), and `equal_product_census.py`
shows that on `mu_16` every accident of degree 3 at `p >= 337` and of degree 4 at `p = 337` has
equal products (`outputs/equal_product_census.txt`). The analogue is faithful at this level.

**Verdict.** The Carlitz setting has the same two regimes as the number field: a norm band
(Proposition 4) and a counting regime in which accidents occur at the rate of the first moment
after free coincidences are removed. The census gives no evidence of any further mechanism, and
none that transfer fails there. The theorems that are available over function fields do not
close the gap. The ABC theorem (Mason-Stothers) bounds the height of a solution of `u + v = 1`
by the number of distinct zeros and poles; transfer needs the opposite kind of statement, that a
given prime `P` of large degree does not divide a specified integral element of small height,
and for that the only general tool in either setting is `deg P <= ` height. The Riemann
hypothesis for curves gives point counts with square-root error, which is the point-counting
route. So the function-field analogue is not easier in any way these experiments could detect,
and it is not a source of counterexamples either.

## 5. What this leaves

- The transfer statement is equivalent to: for `p` large relative to `n`, every triple of depth at
  least 1 has infinite depth. Nothing between depth 1 and infinite depth is forced, so a proof
  cannot proceed by successive approximation in the `p`-adic topology.
- An input that distinguishes accidents must use more than one prime above `p` or more than the
  triple itself. Within a single `F_p` and a single triple, the lift, its obstruction class, its
  cover and its root counter are all generic.
- Not tested here: `p`-adic methods applied to whole families (for example the `p`-adic
  variation of the root counter `R(a)` of Proposition 3 along the pencil parameter, or Dwork-type
  congruences for `f^{p-1}` across the tower `n -> 2n`).

## Reproduce

```
cd scripts/probes/wild_padic
python3 depth_probe.py certs                 # Proposition 1, certificates, about 1 s
python3 depth_probe.py census 16 3 1300      # depth census, about 1 min
python3 depth_probe.py census 64 2 800       # about 10 min
python3 sum_depth.py 128 257
python3 root_counter.py                      # Proposition 3, about 3 s
python3 branch_probe.py                      # Section 3
python3 carlitz_census.py 4 3 13             # Section 4, about 2 min
python3 equal_product_census.py 16 3 2500
python3 equal_product_classes.py ../transfer_separating_inputs/census_32_6.jsonl.gz
```

All scripts use exact integer or `F_2[t]` arithmetic and the standard library only.
