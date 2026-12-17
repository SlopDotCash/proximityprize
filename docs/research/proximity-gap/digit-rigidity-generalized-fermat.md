# Digit rigidity: short vectors of the Step B ideals at generalized Fermat primes

Status, 2026-12-17: **a model result.** No endpoint moves and no prize statement is proved. Every
prime covered by this note is at least `2^(n/2) + 1`, so at `n = 2^30` none of them is in the
sponsor's range `q < 2^256`.

Step B of the [proof programme](grand-challenge-theory.md) asks for the shortest vector, in the
maximum norm, of the ideal `a_r` of `Z[zeta_n]` cut out by `r/2` conjugate degree-one primes above
`p`. AM-GM on the norm answers the question for the Euclidean norm, and loses a factor `sqrt(n/2)`
against the maximum norm; that loss is the gap between the norm band and the counting threshold.
This note proves the maximum-norm statement with no loss for the primes `p = g^(n/2) + 1`. The
argument does not use the size of a norm. It uses carries in base `g`. It also gives the exact
form of a certificate at an arbitrary prime.

Evidence labels: **[P]** written proof in this note, **[C]** exact computation with the script in
[`scripts/probes/wild_padic/`](../../../scripts/probes/wild_padic/), **[H]** heuristic.

## Setting

`m >= 1`, `n = 2m`, `R = Z[X]/(X^m + 1)`. An element of `R` is written `a = sum_{0 <= i < m} a_i X^i`
and `|a|_inf = max |a_i|`, `|a|_1 = sum |a_i|`. It is convenient to extend the coefficient
sequence to all integers by `a_{i+m} = -a_i`; then the coefficient of `X^i` in `X^u a` is
`a_{i-u}`. When `m` is a power of two, `R` is the ring of integers of `Q(zeta_n)`.

## 1. The carry lemma

**Lemma 1 [P].** Let `b` in `R` be nonzero, `u` an odd integer and `g >= 2` an integer. Then

```
|(X^u - g) b|_inf  >=  (g - 1) |b|_inf + 1 .
```

*Proof.* Put `a = (X^u - g) b`, so `a_i = b_{i-u} - g b_i`, and `M = |b|_inf >= 1`. Choose `i` with
`|b_i| = M`. Then `|a_i| >= g M - |b_{i-u}| >= (g - 1) M`. Suppose `|a|_inf = (g - 1) M`. Then
equality holds throughout, so `|b_{i-u}| = M`, and `b_{i-u}` has the sign of `b_i` (otherwise
`|a_i| = (g + 1) M`). Hence `b_{i-u} = b_i`, and the index `i - u` again carries the maximum. By
induction `b_{i-ku} = b_i` for every `k >= 0`. For `k = m` the index is `i - mu`, which is
congruent to `i + m` modulo `2m` because `u` is odd, so `b_{i-mu} = -b_i`. This gives `b_i = 0`,
a contradiction. Since the coefficients are integers, `|a|_inf >= (g - 1) M + 1`. ∎

**Theorem 1 [P].** Let `u_1, ..., u_z` be odd integers, `g_1, ..., g_z >= 2` integers and `c` in
`R` nonzero. Then `a = c prod_t (X^{u_t} - g_t)` satisfies `|a|_inf >= B_z`, where `B_0 = 1` and
`B_t = (g_t - 1) B_{t-1} + 1`. For equal `g_t = g`:

```
|a|_inf >= z + 1                              (g = 2),
|a|_inf >= ((g - 1)^(z+1) - 1) / (g - 2)      (g >= 3).
```

*Proof.* Induction on `z` with Lemma 1. ∎

**Lean [L].** Lemma 1 and Theorem 1 are kernel-checked in the coefficient-sequence form
(sequences `b : Z -> Z` with `b (i + m) = -b i`, the factor `X^u - g` acting by
`i -> b (i - u) - g b i`) as `ProximityGap.DigitRigidity.carry_lemma` and
`ProximityGap.DigitRigidity.digit_rigidity` in
[`DigitRigidityCarry.lean`](../../../ArkLib/Research/ProximityGap/Frontier/DigitRigidityCarry.lean),
with axioms `propext`, `Classical.choice`, `Quot.sound`; `bound_two` gives `z + 1` for `g = 2`.
The identification of the primes with principal ideals (Corollaries 2 and 7) is not formalized.

The bound is attained for `z = 1` by `X - g`, and for `g = 2`, `z = 2`, `m = 16` by 7,040 vectors
(Section 3).

## 2. Generalized Fermat primes

**Corollary 2 [P].** Let `m` be a power of two, `g >= 2`, and suppose `p = g^m + 1` is prime. Then
`g` has order `n = 2m` in `F_p^*`, and for every odd `j` the prime
`P_j = {a in R : a(g^j) = 0 mod p}` is the principal ideal `(X^u - g)` with `u j = 1 mod n`.
Consequently a nonzero integer polynomial `a` of degree below `m` with `a(g^j) = 0 mod p` for `z`
distinct odd residues `j` modulo `n` has a coefficient of absolute value at least `B_z`.

*Proof.* `g^m = -1` in `F_p`, so the order of `g` is `2m`. The element `X^u - g` vanishes at
`X = g^j`, so it lies in `P_j`. Its norm is `prod_{k odd} (zeta^{ku} - g) = prod_{k odd} (zeta^k - g)
= +-(g^m + 1) = +-p`, and `P_j` has index `p`, so the two ideals are equal. Distinct `j` give distinct
primes, and an element of several distinct primes of a Dedekind domain is in their product. ∎

**Corollary 3 [P] (one or two power sums).** Let `p = g^m + 1` be prime, `m` a power of two, and
`S, S'` subsets of `mu_n` in `F_p`. Suppose `sum_{x in S} x^j = sum_{x in S'} x^j` for `z` distinct
odd residues `j`. If `g >= 3` and `z >= 1`, or `g = 2` and `z >= 2`, then
`1_S(x) - 1_S(-x) = 1_{S'}(x) - 1_{S'}(-x)` for every `x` in `mu_n`.

*Proof.* The folded difference `a_i = (1_S - 1_{S'})(g^i) - (1_S - 1_{S'})(-g^i)`, `0 <= i < m`, has
entries in `{-2, ..., 2}` and satisfies the hypothesis of Corollary 2, while `B_1 = g >= 3` and,
for `g = 2`, `B_2 = 3`. ∎

The conclusion of Corollary 3 is the characteristic-0 statement (a vanishing sum of roots of unity
of 2-power order is a sum of antipodal pairs), and it is the input of the antipodal step of the
norm descent of [grand-challenge theory, Section 5.2](grand-challenge-theory.md). I have not
checked that the in-tree descent accepts it at every level; the modulus has the same form one
level down, `p = (g^2)^(m/2) + 1`, which is what the descent needs [H].

**Comparison with the norm band.** For an element of `z` conjugate primes AM-GM gives
`|a|_2 >= p^(z/m)`, hence `|a|_inf >= p^(z/m) / sqrt(m)`, which excludes entries in
`{-2, ..., 2}` only when `p^(2z/m) > 4m`. At `p = g^m + 1` that is `z > log(4m) / (2 log g)`.
Theorem 1 needs `z >= 2` for `g = 2` and `z >= 1` for `g >= 3`, for every `m`. In the terms of
Step B (`r/n >= C / log2 p`): for these primes the statement holds with an absolute constant.
For `g = 2` and `z = 1` it fails, since `X - 2` has entries in `{-2, ..., 2}`; the exact count of
such vectors is the next proposition.

**Proposition 4 [P, C].** Let `m >= 1` and `F = 2^m + 1`. The number of nonzero `a` in
`{-2, ..., 2}^m` with `a(2) = 0 mod F` is `Q_m - 2`, where `Q_m = (1 + sqrt 2)^m + (1 - sqrt 2)^m`.
There is none in `{-1, 0, 1}^m`.

*Proof.* `R/(X - 2) = Z[X]/(X^m + 1, X - 2) = Z/F`, so `a(2) = 0 mod F` holds exactly when
`a = (X - 2) b` in `R`; no primality is needed. By Lemma 1, `|b|_inf <= 1`, and no `a` has
`|a|_inf <= 1`. With `b` in `{-1, 0, 1}^m` the condition `|b_{i-1} - 2 b_i| <= 2` says that
`(b_{i-1}, b_i)` is never `(1, -1)` or `(-1, 1)`, for all `i` with the convention
`b_{-1} = -b_{m-1}`. The number of such `b` is the trace of `T^m P`, where `T` is the
`3 x 3` matrix with rows `(1,1,0), (1,1,1), (0,1,1)` and `P` exchanges the two outer states.
`T` has eigenvalues `1 + sqrt 2`, `1`, `1 - sqrt 2` with `P`-eigenvalues `1, -1, 1`, so the
trace is `Q_m - 1`; remove `b = 0`. ∎

`Q_8 - 2 = 1152` and `Q_16 - 2 = 1,331,712`, as computed (Section 3). The first moment
`5^m / 2^m` is larger by the factor `(2.5 / 2.414)^m`: a Fermat modulus has exponentially fewer
vectors with entries in `{-2, ..., 2}` than a generic prime of the same size.

## 2b. Primes `g^(2m) - g^m + 1`, including the Goldilocks prime

The same argument applies whenever a degree-one prime has a generator with one dominant
coefficient.

**Lemma 6 [P].** Let `b` in `R` be nonzero, `u` odd, `g >= 2`. Then

```
|(X^{2u} + g X^u + g^2) b|_inf  >=  (g^2 - g - 1) |b|_inf + 1 .
```

*Proof.* `a_i = b_{i-2u} + g b_{i-u} + g^2 b_i`. At an index `i` with `|b_i| = M = |b|_inf` this
gives `|a_i| >= (g^2 - g - 1) M`, with equality only if `b_{i-u} = -b_i` and `b_{i-2u} = -b_i`.
In that case `i - u` also carries the maximum, and if equality held there too then
`b_{i-2u} = -b_{i-u} = b_i`, so `b_i = 0`. Hence one of the two indices gives a strict inequality. ∎

**Corollary 7 [P].** Let `m` be a power of two and suppose `p = g^(2m) - g^m + 1 > 3` is prime.
Then `g` has order `6m` in `F_p^*`, exactly one of `g^(2m+1)`, `g^(4m+1)` has order `2m`; call it
`h`. For odd `j` the prime `{a in R : a(h^j) = 0 mod p}` is `(X^{2u} + g X^u + g^2)` with
`u j = 1 mod 2m`. So a nonzero element of `z` of these primes has a coefficient of absolute value
at least `C_z`, with `C_0 = 1` and `C_t = (g^2 - g - 1) C_{t-1} + 1`.

*Proof.* `p` divides `g^(3m) + 1`, so the order of `g` divides `6m` with odd cofactor; it is `6m`
or `2m`. If `g^(2m) = 1` then `g^m = 2` and `p = 3`. So the order is `6m` and `w = g^(2m)` has
order 3. The roots of `X^2 + g X + g^2 = (X^3 - g^3)/(X - g)` are `g w = g^(2m+1)` and
`g w^2 = g^(4m+1)`. The order of `g^k` is `6m / gcd(k, 6m)`, and for `k = 2m + 1` or `4m + 1` the
gcd is 3 or 1 according as 3 divides `k` or not; since `m` is not divisible by 3, exactly one of
`2m + 1`, `4m + 1` is divisible by 3. So `X^2 + g X + g^2` vanishes at `h`, of order `2m`. Its norm
is `prod (x^3 - g^3) / prod (x - g)` over the roots `x` of `X^m + 1`, which is
`(g^(3m) + 1)/(g^m + 1) = p` because `x -> x^3` permutes those roots. The rest is as in
Corollary 2, with Lemma 6 in place of Lemma 1. ∎

For `g = 2`, `m = 32` this is the Goldilocks prime `p = 2^64 - 2^32 + 1` and `mu_64`:
`h = 2^129` has order 64, and `C_1 = 2`. So **a subset of `mu_64` in the Goldilocks field has an
odd power sum equal to zero only if it is a union of antipodal pairs**: its folded indicator has
entries in `{-1, 0, 1}`. AM-GM gives this only for folded weight at most 15 (it needs
`|a|_2^2 < p^(1/16) = 16`). For entries in `{-2, ..., 2}` and two conjugates, `C_2 = 3` and AM-GM
(`|a|_2^2 >= 256 > 128`) both apply. The small analogues `p = 241` (`g = 2`, `m = 4`) and
`p = 6481` (`g = 3`, `m = 4`) have no vector with `c <= 2` and `c <= 5` respectively, against
first moments 2.6 and 2.3 [C].

## 3. Exact counts

`digit_rigidity.py short m p c zmax` counts, by meet in the middle, the nonzero `a` in
`{-c, ..., c}^m` with `a(h^j) = 0 mod p` for `j = 1, 3, ..., 2z - 1`, with `h` of order `2m`. The
count does not depend on the choice of `h`. Output: `outputs/digit_rigidity.txt`.

| `m` | `p` | `c` | `z` | count | first moment `(2c+1)^m / p^z` | Theorem 1 |
|---|---|---|---|---:|---:|---|
| 16 | 65537 `= 2^16 + 1` | 2 | 1 | 1,331,712 | 2,328,000 | `Q_16 - 2` |
| 16 | 65537 | 2 | 2 | 0 | 35.5 | bound 3 |
| 16 | 65537 | 3 | 2 | 7,040 | 7,737 | bound 3, attained |
| 16 | 65537 | 3 | 3 | 0 | 0.12 | bound 4 |
| 16 | 64513, 64577, 64609, 65089, 65633, 65729, 65761 | 2 | 2 | 32, 64, 32, 32, 32, 32, 32 | 35 to 37 | not covered |
| 16 | 65089 | 2 | 1 | 2,343,680 | 2,344,000 | not covered |
| 8 | 257 `= 2^8 + 1` | 1 | 1 | 0 | 25.5 | bound 2 |
| 8 | 257 | 2 | 1 | 1,152 | 1,520 | `Q_8 - 2` |
| 8 | 257 | 2 | 2 | 0 | 5.9 | bound 3 |
| 8 | 65537 `= 4^8 + 1` | 3 | 1 | 0 | 88.0 | bound 4 |
| 8 | 65537 | 4 | 1 | 1,152 | 657 | bound 4, attained |
| 8 | 65521 | 3 | 1 | 48 | 88.0 | not covered |
| 4 | 1297 `= 6^4 + 1` | 5 | 1 | 0 | 11.3 | bound 6 |
| 4 | 1297 | 6 | 1 | 32 | 22.0 | bound 6, attained |
| 4 | 1289 | 5 | 1 | 8 | 11.4 | not covered |

At primes that only divide `g^m + 1` the ideal is strictly larger than `(X^u - g)` and nothing is
claimed; the counts there follow the first moment (`m = 16`: `p = 641`, which divides `4^16 + 1`,
has 371,648 vectors at `c = 2`, `z = 2` against 371,400; `p = 193`, which divides `8^16 + 1`, has
4,097,536 against 4,096,000).

## 4. What a certificate looks like at an arbitrary prime

**Proposition 5 [P] (dual certificate).** Let `m` be a power of two, `p = 1 mod 2m` prime, `h` of
order `2m` in `F_p`, `J` a set of odd residues modulo `2m`, and `t` in `R` nonzero with
`t(h^j) = 0 mod p` for every odd `j` outside `J`. Then every nonzero `a` in `R` with
`a(h^j) = 0 mod p` for all `j` in `J` satisfies `|a|_inf >= p / |t|_1`.

*Proof.* `a t` vanishes modulo `p` at all `m` roots of `X^m + 1` in `F_p`, so `a t` is in `pR`; it
is nonzero because `R` is a domain; so `p <= |a t|_inf <= |a|_inf |t|_1`. ∎

Modulo `p` the admissible `t` are exactly the sequences `t_i = sum_{j in J} c_j h^{-ij}`,
`0 <= i < m`, with `c_j` in `F_p`: linear recurrences of order `|J|` with characteristic roots
`h^{-j}`. So Step B at a prime `p` for the exponent set `J` and entries in `{-2, ..., 2}` follows
from one such recurrence whose least absolute residues satisfy `sum_{i < m} |t_i| < p/2`. At
`p = g^m + 1` and `J = {1}` the choice `c = g^(m-1)` gives `t_i = g^(m-1-i)`, `|t|_1 = (g^m - 1)/(g - 1)`
and the bound `|a|_inf >= g`, which is `B_1`.

For a prime of the sponsor's size the count of candidates is `p^|J|` against the probability
about `(1/n)^m` that a random sequence is that small, so a certificate is expected only when
`|J| log p > m log n`, which is the norm band again [H]. Proposition 5 therefore does not move
the wall. It says what a proof at a specific prime would have to exhibit: a combination of at
most `|J|` characters of `mu_n` that is small in the least-residue sense on a whole interval of
length `n/2`. The generalized Fermat primes are the case in which one character already is.

## 5. The integer avatar gives no accidental pencils

When `mu_n` in `F_p` is generated by a small integer `g`, a configuration of sites has a second
characteristic-0 avatar besides its Teichmuller lift: the integers `+- g^e`. A split pencil over
`Q` on such sites reduces to a split pencil on `mu_n` for every prime dividing `g^m + 1`.

**Computation [C]** (`integer_avatar_search.py g E d`, `outputs/integer_avatar.txt`). For
`g = 2, 3` and sites `+- g^e`, `0 <= e < 12`, there are 924 triples of disjoint pairs with collinear
locators containing exponent 0, and every one of them remains a pencil when `g` is replaced by
`1000003`; so each is an identity in `g`, hence a pencil on `mu_n` in characteristic 0. For
`d = 3` and `0 <= e < 8` there is no split pencil at all. The integer avatar is therefore not a
source of pencils that survive to large primes.

## 6. Limits

- Not proved: anything at a prime below `2^(n/2)`. Both named primes and the BLS prime are far
  below that at `n = 2^30`.
- Not proved: transfer for pencils at generalized Fermat primes. The minors of a pencil have
  coefficients as large as binomial coefficients, and Theorem 1 only excludes coefficients below
  `B_z`.
- The lemma uses that one coefficient of the generator dominates the sum of the others. A
  generator with that property has norm at least `2^m`, so the method cannot be applied to a
  prime of polynomial size in `n` at the top level of the tower.

## Reproduce

```
cd scripts/probes/wild_padic
python3 digit_rigidity.py expand 16 4 3 2000     # Theorem 1 on random inputs
python3 digit_rigidity.py short 16 65537 2 3     # about 10 s
python3 digit_rigidity.py short 16 65537 3 3     # several minutes
python3 digit_rigidity.py short 8 65537 3 2
python3 digit_rigidity.py short 4 1297 5 1
python3 integer_avatar_search.py 2 12 2
python3 integer_avatar_search.py 2 8 3
```
