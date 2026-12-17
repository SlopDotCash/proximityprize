# Accidental split pencils on mu_16 and mu_32: complete prime lists and where the tail comes from

Lane 03 of the 2026-12-16 swarm ([log](swarm-2026-12-16-transfer-overdetermined.md)). Setting of
[the separating-inputs survey](surveys/2026-11-29-transfer-separating-inputs.md): `n = 2^nu`,
`p = 1 mod n`, `g` a primitive `n`-th root of unity in `F_p`, a *pencil of degree `d`* is a
triple `T = (A, B, C)` of disjoint `d`-subsets of `Z/n` whose monic locators
`Z_S(X) = prod_{s in S} (X - g^s)` are linearly dependent. An *accident* is an `F_p` pencil that
is not the reduction of a characteristic-0 pencil.

Nothing here proves a transfer theorem or moves a benchmark endpoint. The results are exact
computations at `n = 16, 32` and one short written argument.

## Summary

1. **All primes at once [P + C].** For a fixed triple the primes at which it is an accident are
   the prime factors of an explicit integer computed in characteristic 0. Running over all
   triples gives the complete list of accident primes, with no bound on `p`. At `n = 16` the
   largest accident primes are **449, 337, 17** for `d = 3, 4, 5`. The per-prime census over all
   primes `p = 1 mod 16` below 70,000 returns the same prime sets.
2. **Production shape `d = n/4 - 2` at `n = 32` [C].** Among triples with a reflection symmetry
   (all four reflection strata, all primes), the largest accident prime is **9697**, attained by
   one Galois class with a reflection exchanging two fibres. The previous largest accident at this
   shape was 1153 ([survey, section 6.1](surveys/2026-11-29-transfer-separating-inputs.md)).
   So "`p > n^C` implies the characteristic-0 classification" is false at the production shape
   for every `C <= log 9697 / log 32 = 2.65` (previously 2.03).
3. **The tail is the reflection strata [C + H].** Inside each stratum the accident counts fall
   like `p^{-r}` with `r` the stratum's number of conditions (`d - 1` generic, about `(d - 1)/2`
   or `(d - 2)/2` with a reflection). The largest accident primes at `n = 32` all come from the
   strata with fewest conditions. At `(32, 5)`, with the census complete below `10^5`, the
   generic stratum (4 conditions) ends at 1697, equal-product triples (3) at 4801 and the
   reflection stratum (2) at 9697.
4. **Obstruction group [P + C].** Every triple has a finitely generated abelian group `Q(T)`,
   computed from `T` alone in characteristic 0, such that `T` is a pencil modulo `P` iff the
   reduction map of the cyclotomic units at `P` factors through `Q(T)`. For generic accidents
   `Q(T) = Z/n + Z/(p - 1)` exactly. No accidental class in the complete `(32, 5)` census with
   finite `Q(T)` in the `(32, 5)` census is a pencil at two different rational primes (15,450
   classes).
5. **Direction (c) of the lane brief is closed [P]** (last section).

## 1. All primes at once

For disjoint `A, B` and `x, y` outside `A u B` put, in `Z[zeta]` with `zeta = zeta_n`,
```
delta(x, y) = Z_B(zeta^x) Z_A(zeta^y) - Z_B(zeta^y) Z_A(zeta^x).
```
**Lemma.** Let `P | p` be a prime of `Z[zeta]` with `p` odd, and let `g` be the image of `zeta`.
Then `T = (A, B, C)` is a pencil modulo `P` iff `P` divides `delta(c_1, c)` for every `c in C`.
Consequently `p` divides `G(T) = gcd_{c in C} N(delta(c_1, c))`, and `G(T) = 0` iff `T` is a
characteristic-0 pencil.

*Proof.* `Z_A(zeta^c)` for `c` outside `A` is a product of differences of distinct `n`-th roots of
unity, which divide `n`, so it is a unit modulo `P`. Hence `P | delta(c_1, c)` says
`Z_B/Z_A` takes the same value at `g^{c_1}` and `g^c`. If `Z_B/Z_A = -alpha/beta` on all of `C`,
then `alpha Z_A + beta Z_B` (of degree at most `d`, leading coefficient `alpha + beta`) vanishes
on `C`. It is not identically zero because `Z_A, Z_B` are coprime and `alpha, beta` are not both
zero, and `alpha + beta != 0` since otherwise a nonzero polynomial of degree below `d` would have
`d` roots. So it equals `(alpha + beta) Z_C`, a pencil. The converse is immediate. The same
argument in `Q(zeta)` gives the characteristic-0 statement. `N(delta)` is an integer multiple of
`N(P) = p` when `P | delta`. QED.

**Completeness.** The affine maps `x -> u x + t` (`u` odd) act on triples. The rotation
`x -> x + t` multiplies all points by `g^t` and maps pencils modulo `P` to pencils modulo `P`;
`x -> u x` corresponds to the Galois automorphism `zeta -> zeta^u`, which maps pencils modulo `P`
to pencils modulo another prime above the same `p`. So the set of rational
primes at which some triple of an orbit is an accident depends only on the orbit, and it is
enough to let `A` run over orbit representatives and `B, C` over everything else. For each
candidate `p = 1 mod n` dividing `G(T)` the script tests all `n/2` primitive roots `g` directly.

Implementation: `allprimes.py` (all triples), `sym_allprimes.py` (reflection strata),
`scripts/probes/transfer_overdetermined/`. Norms are resultants with `x^{n/2} + 1` in python-flint.
Factors `q < 10^4` with `q != 1 mod n` are stripped before factoring.

### Results at n = 16 (all triples, all primes)

| `d` | primes with an accident | largest |
|---:|---|---:|
| 3 | 17, 97, 113, 193, 337, 353, 449 | 449 |
| 4 | 17, 97, 113, 337 | 337 |
| 5 | 17 | 17 |

Cross-check: `penum` over every prime `p = 1 mod 16` below 70,000 (`outputs/x16_<d>.txt`) finds accidents
at exactly these primes. The survey's census reached 4,993 and 65,537 and agrees.

### Reflection strata at n = 32 (all primes)

Every reflection of `Z/n` is conjugate by a rotation to `sigma_0(x) = -x` (fixed points `0`,
`n/2`) or `sigma_1(x) = 1 - x` (none). Strata: `swap_s` (`sigma_s` fixes `A` and exchanges `B`,
`C`) and `fix_s` (`sigma_s` fixes all three fibres). Number of accident classes under the affine
group, by prime:

| `(n, d)` | stratum | primes (affine classes) | largest |
|---|---|---|---:|
| (32, 5) | swap0 | 97 (245), 193 (53), 257 (35), 353 (22), 449 (6), 577 (5), 641 (5), 673, 769 (2), 929 (2), 1153 (2), 1249, 1601 (2), 2081, 9697 | **9697** |
| (32, 6) | swap0 | 97 (351), 193 (85), 257 (38), 353 (17), 449 (20), 577 (3), 641 (6), 673 (9), 929 (3), 1153 (2), 1217, 1249, 1889, 2017, 4673, 5569, 7681, 9697 | **9697** |
| (32, 6) | swap1 | 97 (20), 193 (4), 449 | 449 |
| (32, 6) | fix0 | 97 (84), 193 (26), 257 (11), 353 (7), 449 (6), 577, 641 (3), 673, 1153, 1889, 2657 | 2657 |
| (32, 6) | fix1 | 97 (156), 193 (45), 257 (17), 353 (16), 449 (8), 577 (5), 641, 673 (2), 769 (2), 929 (2), 1153, 1217, 1409 (3), 1889 (2), 2017, 2113, 5953 | 5953 |

| (32, 6) | swapr | 97, 193, 257, 353, 449, 641, 1889 | 1889 |
| (32, 7) | swap0 | 97, 193, 257, 353 | **353** |
| (32, 7) | swap1, fix0, fix1, swapr | no admissible triples for odd `d` | none |
| (32, 8) | swap0 / swap1 / fix0 / fix1 / swapr | see `outputs/sym_32_8_*.txt` | 257 / 97 / 193 / 193 / 193 |
| (32, 9) | all four reflection strata | none at any prime | none |
| (32, 4) | swap0 / swap1 / fix0 / fix1 / swapr | see `outputs/sym_32_4_*.txt` | 32257 / 1409 / 1,603,073 / 2,289,697 / 1409 |

(Unmarked counts are 1; `swapr` is the half-turn `x -> x + n/2` fixing `A` and exchanging
`B, C`, which needs `d` even.) Together these are all accidents with a nontrivial Moebius symmetry
(Proposition in Section 4), so at `(32, 6)` the largest accident prime with any symmetry is 9697,
and at `(32, 7)` it is 353, the prime of the known certificate. `verify_certs.py` checks the large-prime certificates with the standard
library only: the `F_p` dependence at the stated `g` and the failure of dependence over
`Z[zeta_32]`. The `(32, 6, 9697)` certificate is
`A = {0, 2, 6, 16, 26, 30}`, `B = {1, 3, 7, 15, 22, 28}`, `C = {4, 10, 17, 25, 29, 31}`,
`g = 2741`; it is unramified at `0` and `infinity` and `sigma_0` fixes `A` and exchanges `B, C`.
The four triples with this `A` listed in the output are two pairs of Galois conjugates of one
affine class.

## 2. Condition counts and the tail

For a reflection `sigma(x) = s - x` exchanging `B` and `C`, a direct computation gives
`R(sigma x) = kappa / R(x)` for `R = Z_C/Z_B` and `kappa = g^{sum C - sum B}`. So on a
`sigma`-stable `A` the condition "`R` constant on `A`" reduces to one condition per `sigma`-orbit
in `A` other than a chosen base point, plus at most one sign condition: `(d - 1)/2` conditions
for odd `d`, `(d - 2)/2` plus a sign for even `d` with both fixed points in `A`, `d/2` for
fixed-point-free `A`. This is the count the identities survey used for its inversion family.
If instead `sigma` fixes all three fibres, the same computation gives
`R(sigma x) = g^{sum B - sum C} R(x)`, so a pencil needs the integer congruence
`sum B = sum C (mod n)` and then one condition per `sigma`-orbit of `A` beyond the first
(two conditions at `d = 6`).

Observed decay (affine classes per prime): the generic `(32, 5)` census class counts at
`p = 97, 193, 353` are 14373, 1003, 95, ratios `2^{3.84}` per doubling of `p` (expected
`2^4`). The `(32, 5)` swap0 counts 245, 53, 22 fall by about `2^{2.2}` per doubling (expected
`2^2`). With `N_s` triples in a stratum carrying `r_s` conditions the expected number of
accidents above `X` is about `N_s X^{1 - r_s} / ((r_s - 1) log X)` per residue class; strata with
`r_s = 2` therefore reach much further than the generic stratum at `n = 32`. This is
consistent with every largest prime above: 9697 at `(32, 5)` and `(32, 6)` both come from
`r = 2` strata.

The per-prime `penum` census at `(32, 5)`, complete over all primes `p = 1 mod 32` below
99,809 (`strata_max.py`), separates the three kinds of accident cleanly:

| stratum at `(32, 5)` | conditions | largest accident prime | classes at 97, 193, 353 |
|---|---:|---:|---|
| generic (trivial stabiliser, distinct fibre products) | 4 | 1697 | 12889, 813, 54 |
| Case II (trivial stabiliser, equal fibre products) | 3 | 4801 | 1239, 137, 19 |
| reflection exchanging two fibres | 2 | 9697 (all primes) | 245, 53, 22 |

The largest prime grows exactly as the number of conditions falls.

At the production shape `(32, 6)` the census is complete over all primes `p = 1 mod 32` below
20,000 (`outputs/strata_32_6.txt`, `outputs/rank_mech_32_6.txt`):

| stratum at `(32, 6)` | largest accident prime | classes at 97, 193, 353 |
|---|---:|---|
| generic (trivial stabiliser, distinct fibre products) | **449** | 2742, 81, 5 |
| Case II (equal fibre products) | 353 | 212, 10, 2 |
| any Moebius symmetry (complete over all primes, Section 1) | 9697 | 608, 159, 40 |

By cause of rank deficiency (Section 3b): full rank, no symmetry, 2871 classes, largest 449;
value coincidences only, 126, largest 353; product coincidences without symmetry, 81, largest
257; all symmetric classes are deficient (966 classes, largest 9697). So at the production
shape on 32 sites, every accident above 449 below 20,000 has a reflection symmetry.

### Generic triples at (32, 3), all primes

`allprimes.py 32 3` (all triples, all primes; about two hours on 16 cores) finds accidents at
161 primes; the largest is **753,793** (`outputs/ap_32_3.txt`). With only `d - 1 = 2` conditions the counting cutoff is
far out, as expected.

Since the strata lists are complete over all primes, the tail can be tested without a cutoff.
`fit_strata.py` fits `h(p) = c p^{-r}` to the number of affine classes over `17 < p < 1200` and
sums the fit over all primes `p = 1 mod 32` above the largest observed accident prime:

| stratum | fitted `r` | largest accident prime | predicted classes above it | above twice it |
|---|---:|---:|---:|---:|
| (32, 5) swap0 | 2.10 | 9697 | 0.84 | 0.35 |
| (32, 6) swap0 | 2.10 | 9697 | 1.15 | 0.49 |
| (32, 6) fix1 | 2.05 | 5953 | 1.29 | 0.61 |
| (32, 6) fix0 | 1.77 | 2657 | 5.09 | 2.80 |

The fitted exponents agree with the condition counts (`r = 2` for these strata), and the observed
tails end where the fit predicts about one more class, or earlier. There is no excess of accidents
at large `p` beyond the first moment of each stratum.

The extreme case is a stratum with one condition. At `(32, 4)`, a reflection fixing all three
fibres leaves the congruence `sum B = sum C (mod 32)` and a single `F_p` condition
`R(a_1) = R(a_0)`, that is, one algebraic integer `delta` must lie in `P`. Such a triple is an
accident at every prime dividing `N(delta)`, so the counting heuristic gives no cutoff and the
largest primes are set by norm size: 1,603,073 and 2,289,697 (`log p / log n = 4.22`). At the
production shape a Moebius symmetry lowers the count only to about `(d - 2)/2`, of order `n/8`.
Whether some non-symmetric degeneracy (additive, like Case II, or a low-rank relation lattice,
Section 3) can leave `O(1)` conditions on many triples is a characteristic-0 question that this
note does not settle; it is the precise place where the counting heuristic could fail.

[H] At production the same bookkeeping gives every reflection stratum about `n/8` conditions and
about `exp(n H / 2)` triples, so the reflection strata have the same critical prime
`exp(H(theta)/theta)` (about 256 at `theta = 1/4`) as the generic stratum, with a tail that is
negligible because `r` is huge. The heavy tails at `n = 32` are a small-`n` effect of `r <= 3`.
This is a heuristic; nothing here bounds the number of accidents at a given prime.

The multiplicative rank of the relation lattice (Section 3) does not see every reduction of the
condition count: the generic `(32, 5, 4801)` accident has full rank 4 but equal fibre products
(Case II), which removes one additive condition, as the identities survey observed.

## 3. The obstruction group Q(T)

Write `eps_r = 1 - zeta^r` (`r` odd, `1 <= r < n/2`); these are multiplicatively independent
modulo roots of unity and every difference `zeta^x - zeta^y` is `zeta^t prod eps_r^{e_r}` with
explicit integers (from `1 - Y^{2^a} = prod_{w^{2^a} = 1} (1 - wY)`). Let `Cyc~ = Z^{n/4} + Z/n`
be the abstract group on these symbols, and `Lambda~(T)` the subgroup generated by the exponent
vectors of `R(x)/R(y)` for `x, y` in one fibre (all three fibres, with the matching ratio). Then
`T` is a pencil modulo `P` iff the reduction homomorphism `Cyc~ -> F_p^*` kills `Lambda~(T)`
(this is the definition of a pencil rewritten; `pog.py --selftest` checks it against the direct
test on random triples and the eight certificates). Put `Q(T) = Cyc~ / Lambda~(T)`; `Lambda~(T) = 0` iff `T` is a characteristic-0 pencil. If `Lambda~(T)` has full
rank, `Q(T)` is finite and every accident prime satisfies `M_P | exp Q(T)`, where `M_P` is the
order of the image of the cyclotomic units (`M_P = p - 1` at every census prime).

Computed for all 15,897 accidental classes of the `(32, 5)` census over the primes
`p = 1 mod 32` below 78,017 (`qtype.py`, `outputs/qtype_32_5.txt`): 12,437 (78%) have
`Q(T) = Z/32 + Z/(p - 1)` exactly, i.e. the relation vectors of the triple generate the whole
kernel of reduction at `P`; 3,013 have another finite `Q`; 447 (mostly reflection-symmetric) have
`Q` of positive free rank. For the 15,450 classes with finite `Q`, every prime
`q = 1 mod 32` with `(q - 1) | exp Q(T)` was tested directly (`multi.py`): no class is a pencil at
two rational primes. Together with the Teichmueller-depth result of the wild-padic lane, accidents
behave like transversal, isolated solutions.

## 3a. Characteristic-0 near-pencils: how many conditions a coincidence can absorb

The low-rank accidents of Section 3 with trivial stabiliser have a simple cause: `R_A` is
*exactly* constant, in `Q(zeta)`, on `d - 1` of the `d` points of `A`. Call `(B, C, A')` a
*near-pencil of defect `k`* if `R = Z_C/Z_B` takes one value on exactly the `d - k` points
`A'` of `mu_n` outside `B u C`, in characteristic 0. A triple `(A' + X, B, C)` with `|X| = k` is
then a pencil modulo `P` iff `P` divides the `k` algebraic integers `delta(a_0, x)`, `x in X`: `k`
conditions, all primes read off from one gcd of norms.

`nearpencil.c` lists every near-pencil of defect at most `K` exactly: by independence of the
`eps_r`, `R(x) = R(y)` in `Q(zeta)` iff the integer exponent vectors and torsion agree, so value
classes are found by sorting integer vectors (`B` over affine representatives, `C` over all
`d`-subsets). `np_primes.py` then gives the accident primes of each stratum over all primes.

| `(n, d)` | defect 1: classes, largest accident prime | defect 2: classes, largest accident prime |
|---|---|---|
| (32, 5) | 6, **257** | 273, **449** |
| (32, 6) | **none exist** (only the 8 characteristic-0 pencil lines) | 111, **2657** |
| (32, 7) | **none exist** | **none exist** |

**Bound on coincidences [P, from the in-tree three-centre lemma].** If `Z_C/Z_B` takes one value
at three sites of one parity class, then `B` and `C` are invariant under `i -> i + n/2` on the
opposite class ([quarter-dyadic-parity.md](quarter-dyadic-parity.md), kernel-checked
`DyadicAntiperiodicReflection`, `DyadicParityLemma`). Hence if neither parity class carries this
invariance, every characteristic-0 value class of `R` has at most two sites per parity class and
at most four in all, and for every triple `(A, B, C)` with such `(B, C)` the `d` values
`R(a)`, `a in A`, fall into at least `ceil(d/4)` distinct elements of `Q(zeta)`. A pencil modulo
`P` then needs at least `ceil(d/4) - 1` coincidences modulo `P` between distinct cyclotomic
numbers. At the production shape that is at least `2^26 - 1` coincidences, unless `B, C` carry
antipodal structure on a parity class, which is the case the in-tree parity descent addresses.
The coincidences need not be independent (the reflection strata of Section 1 link `R(x)` and
`R(sigma x)` multiplicatively), so this bounds what value coincidences can absorb, not the number
of independent conditions.

`np_check.py` confirms the lemma on every class found (no violations), and shows more: at `(32, 5)`
every value class of size 3 or 4, and at `(32, 6)` every class of size 4 except 16 of 377 (split
2 + 2), has `B, C` antipodally invariant on some parity class.

## 3b. Every rank deficiency observed has one of three causes

For an accident and its fibre of least relation rank `r`, let `m` be the number of distinct
characteristic-0 values of `R` on that fibre; always `r <= m - 1 <= d - 1`. `rank_mech.py`
sorts all accidental classes of the `(32, 5)` census (all primes `p = 1 mod 32` below `10^5`):

| cause | classes | largest accident prime |
|---|---:|---:|
| none (`r = d - 1`; includes Case II) | 14,446 | 4801 |
| value coincidences only (`r = m - 1 < d - 1`, near-pencil type), no symmetry | 847 | 2593 |
| a reflection symmetry (`R(sigma x) = kappa / R(x)`) | 383 | 9697 |
| a multiplicative dependency among distinct values, no symmetry | 221 | 641 |

The last kind is a *product coincidence*: in every example inspected (`multdep_show.py`) the
dependency is `R(a) R(b) = R(c) R(e)` up to a root of unity for four points of the fibre, with no
dihedral or affine symmetry of the triple. The three-centre lemma controls single coincidences
`R(a) = R(b)`; nothing in the tree controls product coincidences. A characteristic-0 bound on
the additive relations `sum c_x E(x) = 0` among the exponent vectors of one fibre would bound the
rank deficiency, and hence the condition count, of every non-symmetric triple.

## 3c. All relations on one parity class point along one real line [P + C]

**Lemma.** Let `B, C` be disjoint, `w = 1_C - 1_B`, `R = Z_C/Z_B`, and `X` a set of sites of one
parity class outside `B u C`. Put `v(j) = w(j) - w(j + n/2)` for `j` of the other parity, and
`F(k) = sum_j v(j) zeta^{-kj}`. If `prod_{x in X} R(zeta^x)^{c_x}` is a root of unity
(`c in Z^X`), then `Re(beta_k(c) F(k)) = 0` for every odd `k`, where
`beta_k(c) = sum_x c_x zeta^{kx}`.

*Proof.* Rotate so that `X` is even. The automorphism `tau: zeta -> -zeta` fixes `zeta^x` for even
`x` and maps `zeta^j` to `zeta^{j + n/2}` for odd `j`, so up to a root of unity
`R(x)/tau(R(x)) = prod_{j odd} (1 - zeta^{j - x})^{v(j)}`. Apply `tau` to the relation and divide:
`prod_x prod_{j odd} (1 - zeta^{j-x})^{c_x v(j)}` is a root of unity. The units `1 - zeta^t`,
`t` odd, are independent modulo roots of unity up to `t -> -t`, so
`sum_x c_x (v(x + t) + v(x - t)) = 0` for every `t` (for even `t` both terms vanish). The Fourier
coefficient at `k` of the left side is `beta_k(c) F(k) + beta_{-k}(c) F(-k)`, and
`beta_{-k} = conj(beta_k)`, `F(-k) = conj(F(k))` since `c, v` are real. `F(k) = 0` for even `k`
by antiperiodicity. QED.

Since `F(uk) = sigma_u(F(k))`, either `v = 0` (`B` and `C` are antipodally invariant on the
other class) or `F(k) != 0` for every odd `k`. In the second case, in each complex embedding all
`beta(c)` of all relations lie on one real line through 0 (the line `i R / F(k)`). Two
consequences:

1. *Three-centre lemma* (in tree): `R(a) = R(b) = R(e)` gives `zeta^a - zeta^b` and
   `zeta^b - zeta^e` parallel, impossible for three points on a circle.
2. *New:* two coincidences `R(a) = R(b)` and `R(a') = R(b')` inside one parity class give
   parallel chords in every embedding, that is `a + b = a' + b' (mod n)`. So unless `B, C` are
   antipodal on the other class, all value coincidences inside one parity class are pairs of one
   reflection `x -> s - x`, with the same `s`.

`line_lemma_check.py` checks the lemma numerically on every relation of every accident in the
census files at `(32, 5, p)` for `p = 193, 641` and at `(32, 6, 9697)` (188, 16 and 4 relations
with `beta != 0`, residual at most `1e-13`). `chord_check.py` tests consequence 2 on the census
files `(32, 5, 97)` and `(32, 6, 97)`: 16 and 254 parity classes carry two or more coincidence
pairs without antipodal invariance, and in every one all pairs have the same sum. The lemma does
not bound the rank of the relation
lattice by itself: the relations modulo antipodal-pair relations map into a space of dimension
`n/8` over `Q`, which is about the size of one parity class of a production fibre.

*Reduction to a support problem [P].* The relations `c` with `beta(c) = 0` are exactly those with
`c_x = c_{x + n/2}` on antipodal pairs inside `X` (relations between norms to `mu_{n/2}`). The
set `L = {beta in Q(zeta^2) : G beta in i R}`, `G = F(1)`, is closed under multiplication by
`K = Q(zeta^2)^+` and is not all of `Q(zeta^2)` when `G != 0` (test `beta = 1` and
`beta = zeta^2`), so `L = K beta_0` for one `beta_0`. If `X` contains no antipodal pair, the
`zeta^x` (`x in X`) are, up to sign, distinct power-basis vectors of `Q(zeta^2)`, and therefore
```
rank deficiency of the relations on X  <=  dim_Q { kappa in K : kappa beta_0 is supported on X }.
```
When `beta_0` is a monomial (`G` real or imaginary up to a power of `zeta`, which happens when
`v` is symmetric or antisymmetric under a reflection) the right side counts reflection pairs
inside `X`: the reflection stratum. A bound of the form `o(|X|)` for every other `beta_0` is an
uncertainty principle for multiplication by real elements of `Z[zeta_{n/2}]`; it would bound the
rank deficiency of every non-symmetric, non-antipodal fibre. This is the most concrete open step
this lane leaves.

## 4. Direction (c) is closed for unramified pencils [P]

Section 7(D) of the theory note suggests moving an unramified pencil to one with large `e_inf`
so that the Lagrange-weight identity gives more vanishing power sums. Let `phi = Z_A/Z_B`;
`e_0, e_inf` are its ramification indices at the source points `0, infinity`.

1. A Moebius change of the target does not change source ramification. Choosing another pair of
   fibres as numerator and denominator is such a change.
2. A Moebius map `N` of the source mapping `mu_n` onto itself is `x -> zeta x` or
   `x -> zeta / x` by the Proposition below, so it fixes or swaps `0` and `infinity` and
   `{e_0, e_inf}` is unchanged. A source map not preserving `mu_n` loses the hypothesis that the
   fibres lie in `mu_n`, on which norm descent depends.
3. Composing with `x -> x^k` multiplies `e_0, e_inf` by `k`, but the fibres become `x^k`-preimages:
   their `j`-th power sums vanish unless `k | j`, and equal `k` times the `(j/k)`-th power sums of
   the original fibres otherwise. The new identities for `j < 2k` reduce to the old `j = 1`.

So for unramified pencils (every accident in the tree and here) the identity gives only `j = 1`.

**Proposition [P].** Let `F` be a field containing a cyclic group `mu_n` of order `n >= 3`, with
`char F` not dividing `n (n - 1) / 2`. Every `N in PGL_2(F)` with `N(mu_n) = mu_n` is
`x -> zeta x` or `x -> zeta / x` with `zeta in mu_n`. This applies to `F_p` with `p = 1 mod n`.

*Proof.* Write `N(x) = (a x + b)/(c x + d)`. For `x in mu_n`, `N(x) in mu_n`, so `c x + d != 0` and
`(a x + b)^n = (c x + d)^n`. The polynomial `(a x + b)^n - (c x + d)^n` has degree at most `n` and
vanishes on `mu_n`, so it equals `kappa (x^n - 1)`. If `kappa = 0`, then `a x + b` is a constant
multiple of `c x + d` and `N` is singular. Comparing the coefficients of `x^1` and `x^2`, which
carry the nonzero factors `n` and `n(n-1)/2`, gives `a b^{n-1} = c d^{n-1}` and
`a^2 b^{n-2} = c^2 d^{n-2}`. If `a, b, c, d` are all nonzero, dividing gives `a/b = c/d`, so
`ad = bc`, impossible. If `b = 0` then `a d != 0` and the first equation forces `c = 0`; so `N` is
`x -> (a/d) x`, and `a/d in mu_n`. If `a = 0` then `b c != 0` and the second equation forces
`d = 0`; so `N` is `x -> (b/c)/x`, and `b/c in mu_n`. The cases `c = 0` and `d = 0` are the same
two by symmetry. QED.

Consequences. (i) Item 2 above holds over `F_p`, not only over `C`. (ii) A Moebius symmetry of
an `F_p` pencil that preserves `mu_n` and permutes the fibres is a rotation or a reflection of
`Z/n`. A rotation fixing all three fibres makes the pencil an `x^2`-pullback; the only other
nontrivial cases are a reflection fixing or exchanging fibres, and the half-turn `x -> -x`
exchanging two fibres (a 2-group cannot permute three fibres cyclically). These are exactly the
strata enumerated in Section 1. There are no symmetric strata special to `F_p`.

## Reproduce

```
cd scripts/probes/transfer_overdetermined
python3 allprimes.py 16 3 16          # likewise d = 4, 5; about a minute each
python3 sym_allprimes.py 32 6 swap0 16   # strata swap0 swap1 fix0 fix1; minutes
python3 verify_certs.py
python3 pog.py --selftest
python3 qtype.py RAWDIR 32 5; python3 multi.py RAWDIR 32 5   # RAWDIR: penum census files
bash census_job.sh                     # per-prime penum census (hours, 16 threads)
python3 strata_max.py RAWDIR 32 5      # largest prime per stratum in the census
gcc -O3 -march=native -pthread -o nearpencil nearpencil.c
python3 breps.py 32 6 > br.txt; ./nearpencil 32 6 2 16 < br.txt > np2_32_6.txt
python3 np_check.py 32 np2_32_6.txt; python3 np_primes.py 32 6 np2_32_6.txt 16 2
```
Saved outputs are in `outputs/`.

## What is not proved

No transfer statement at any production shape. The complete lists cover `n = 16` and the
reflection strata at `n = 32`. For trivial-stabiliser triples at `n = 32` the evidence is the
per-prime census, which is complete only up to its stated bound. The condition-count model is a
heuristic.
