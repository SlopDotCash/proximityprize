# Sporadic finite-field three-fibre pencils decay away: a census at n = 32

The P1 rate-1/2 MCA cell turns entirely on one finite-field question. Over the complex numbers
(and over every cyclotomic field) the punctured four-word list at the first count
`268,435,457` is excluded by the dyadic parity / three-center theorem
([half-four-fiber-parity.md](half-four-fiber-parity.md)): the list would force three complete
fibres of a degree-`2^28-1` pencil on `μ_{2^30}`, impossible over `C` because the odd part of
`2^28-1` exceeds `3`. The known transfer bound needs a splitting prime above
`2^{(2h-1)n/2}`, astronomically larger than `P1`. So the only way `268,435,457` could fail is a
**sporadic finite-field configuration** — a three-fibre pencil that exists over `F_{P1}` without
lifting to characteristic zero. Whether such a thing exists at `P1` is the open crux. This note
maps the sporadic landscape exactly on the smallest honest instance.

Evidence classes: `[C]` reproducible exact computation, `[H]` heuristic.

## The object and the right small instance

A **three-full-fibre pencil of fibre size `m`** on `μ_n ⊂ F_p` is three pairwise-disjoint
`m`-subsets `Z, P, V` of `μ_n` whose monic degree-`m` locators `L_Z, L_P, L_V` are collinear in
the affine space of monic degree-`m` polynomials (`L_V = aL_Z + bL_P`, `a+b=1`), i.e. three
complete fibres of one degree-`m` rational map lie in `μ_n`. The critical size for the half-rate
endpoint is `m = h-1 = n/4 - 1`.

Over `C` such a pencil exists iff the odd part of `m` is `1` or `3` (three complete fibres of a
degree-`m` map on roots of unity). Hence:

- **`n = 16`, `m = 3`** has odd part `3` — the char-0 *allowed* boundary. Not a test of the
  obstruction.
- **`n = 32`, `m = 7`** has odd part `7 > 3` — the **first** size at which the char-0 exclusion
  is non-trivial, and the smallest honest probe of the sporadic question.

## A completeness correction to the shared pencil-search tooling

The three-fibre-pencil property is **not** affine-invariant over `F_p`. The affine group of
`Z/n`, `i ↦ ti + b` (`t` odd), acts on `μ_n` by `x ↦ x^t ζ^b`. The rotations `ζ^b` and the
inversion `t = -1` preserve collinearity of monic locators (rotation is the substitution
`X ↦ ζ^{-b}X` plus a common scaling; inversion reverses coefficient vectors), but a power map
`x ↦ x^t` with `t ≠ ±1` is **not** a field automorphism of `F_p` (all `n`-th roots already lie in
`F_p`), and it destroys the property. Verified at `p = 97, n = 32`: a genuine three-fibre pencil
stays a pencil under every rotation and under `t = -1`, but is broken by `t = 3, 5, 7, 9, 15`.

Consequently a search that reduces the first fibre to orbit representatives under the **full
affine group** (the previous tooling's `reps_32_7.txt`, `6{,}903` reps) is **incomplete**: it can
miss a pencil all of whose fibres are affine- but not dihedral-canonical, so its `0`-hit verdicts
are unreliable false negatives. The correct symmetry is the dihedral group `D_n` (rotations +
inversion, order `2n`); at `n = 32, a = 7` that is `52{,}819` first-fibre representatives
(`gen_dihedral_reps.py`). All counts below use the dihedral reps. (Any lane running the
`cbsearch`/`reps` tooling for a pencil or collinearity property over `F_p` must do the same.)

## Census results (dihedral reps, exhaustive, exact `F_p`)

**`n = 16`, `m = 3` (char-0 allowed).** `[C]` Three-fibre pencils exist at *every* tested prime
`p ≡ 1 (mod 16)`: `16{,}192` at `p = 17` (`μ_16 = F_17^×`), `160`–`224` at `97, 113, 193`, dozens
higher. As expected for odd part `3`.

**`n = 32`, `m = 7` (char-0 excluded, odd part `7`).** `[C]` Every pencil here is a genuine
finite-field accident (none lifts to `C`). Distinct three-fibre pencils, primes `p ≡ 1 (mod 32)`:

| `p` | 97 | 193 | 257 | 353 | 449 | 577 | 641 | 673 | 769 | 929 | 4,001 | 65,537 | 786,433 | ≈2³¹ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| distinct pencils | 598 | 10 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

**Every** prime `p ≡ 1 (mod 32)` below `1000` has been tested (they are `97, 193, 257, 353, 449,
577, 641, 673, 769, 929`), so this is a *complete* statement there:

> `[C]` The primes `p ≡ 1 (mod 32)` below `1000` at which a degree-7 three-fibre pencil exists on
> `μ_32` are **exactly** `{97, 193, 257, 353}` (with `598, 10, 2, 2` distinct pencils); every other
> such prime below `1000`, and each of the tested larger primes `4001, 65537, 786433, ≈2³¹`, admits
> none. Each verdict is exhaustive over all `52{,}819` dihedral reps.

The counts follow the `p^{-6}` heuristic below (expected count `<1` near `p ≈ 400`), so admission
is hit-or-miss above `353`. **Caveat:** these corrected (dihedral-reps) counts differ from the
earlier full-affine search, which reported `0` at several admitting small primes (e.g. `353`) —
false negatives of the completeness bug, so only dihedral-reps verdicts are reliable. The largest
*found* admitting prime is `353`; the census tests specific primes, so for primes above `1000`
(other than the four tested) and in particular at `P1`, admission is a defect-norm question (next
section), and the magnitude bound allows much larger `n=32` admitting primes, so `353` is not a
proven maximum. One `p = 97` witness, independently verified rank-1:
`Z = {0,1,2,3,4,6,10}`, `P = {5,12,18,19,24,25,27}`, `V = {9,14,15,16,23,26,29}` (exponents of
`μ_32`), locator-difference direction `(1,76,83,29,83,7,41)` over `F_97`.

**Four-fibre pencils (`M_31 = n-4` object).** `[C]` At `p = 97` the `598` three-fibre pencils lie
on distinct pencil lines each carrying *exactly three* complete fibres; **none carries four**. No
four-full-fibre pencil at `97, 193, 257`. So even where three-fibre pencils are abundant, the
four-fibre configuration that would make `M_31 = n-4` is absent — matching `n = 16`, where a
four-fibre pencil occurs only at the degenerate `p = 17` (`μ_16 = F_17^×`; no such prime exists at
`n = 32`, since `μ_32 = F_p^×` needs `p = 33`).

## The admitting-prime mechanism (cyclotomic defect norms)

`[C]` Each sporadic pencil admits at one specific prime, and that prime is an explicit cyclotomic
invariant of the configuration. For disjoint exponent sets `Z,P,V` the monic locators
`L_Z,L_P,L_V ∈ Z[ζ_32][X]` give a `2×7` coefficient-difference matrix (rows `L_Z-L_P`,
`L_V-L_P`); the pencil condition is that all `21` of its `2×2` minors `δ_{ij} ∈ Z[ζ_32]` vanish.
Over `C` they do not all vanish (char-0 exclusion), so each `δ_{ij}` has a nonzero rational norm,
and `p` admits the configuration iff a prime above `p` divides every `δ_{ij}`, i.e.
`p | gcd_{ij} N(δ_{ij})`. Computed exactly (`defect_norm.py`, norms as resultants against `Φ_32`):

| witness (admits at) | `gcd_{ij} N(δ_{ij})` |
|---|---|
| `p = 97` | `2^4 · 97^2` |
| `p = 97` (second triple) | `2^7 · 97^2` |
| `p = 193` | `2^12 · 193^2` |
| `p = 257` | `2^6 · 257^2` |

(Three further `p = 97` triples give `2^3 · 97^2` each — seven witnesses computed in all, every one
`2^a · p^2`.)

A complementary sample (`sample_defect.py`, 150 random disjoint triples at `n = 32`): **every one
has defect-norm gcd a pure power of 2** — odd part `1`, so a generic triple admits a three-fibre
pencil at **no** odd prime. Pencil-admitting triples are therefore rare and special; the census
located them at `97, 193, 257` and found none at the tested primes `4,001`–`2³¹`.

In every case the gcd of the minor norms is `2^a · p^2` with `p` the **unique** admitting prime
`≡ 1 (mod 32)` — the admitting prime appears to the **second power**, and no other odd prime
divides it.

The second power is explained `[P]`. Since `p ≡ 1 (mod 32)`, `p` splits completely in
`Z[ζ_32]`: `(p) = ∏_{a ∈ (Z/32)^×} P_a`, where `P_a` is the prime for the embedding
`ζ_32 ↦ g^a` (`g` a chosen primitive root in `F_p`). A configuration admits for the generator
`g^a` iff `P_a` divides every minor `δ_{ij}`. The inversion `x ↦ x^{-1}` is a Möbius map of
`P^1`, so it carries three complete fibres of a degree-`m` map to three complete fibres of another
— it preserves the pencil property (confirmed: the `p=97` witness stays a pencil under `t=-1`, and
is broken by `t = 3,5,7,9,15`). Hence a configuration admitting for `g^a` also admits for
`g^{-a}`, so **both** `P_a` and `P_{-a}` divide every `δ_{ij}`, giving `p^2 | N(δ_{ij})` and
`p^2 | gcd`. It is *exactly* `p^2` (not higher) precisely because the power maps `t ≠ ±1` destroy
the pencil `[C]`, so no third prime `P_{ta}` above the *same* `p` divides — the admitting embeddings of a given
prime are exactly the dihedral pair `{a, -a}`. Verified directly for the `p=97` witness: the
configuration is a pencil at exactly the two embeddings `ζ ↦ 19^{13}` and `ζ ↦ 19^{19}`, and
`19 ≡ -13 (mod 32)` — a single `{a,-a}` pair. This argument fixes the exponent of `p` at exactly
`2` **[P]**; that the odd part involves only the *single* prime `p` (and not a second unrelated
admitting prime `p'`) is an `[C]` observation over all seven witnesses, not proved here — ruling it
out is the open structural question (`§Interpretation`). (The "`2^a·`" factor is the ramified prime
`2`, irrelevant to admission since `2 ≢ 1 (mod 32)`.) So a configuration admits at `p` exactly when `p` divides this defect norm, and at
`n = 32` those norms are small (`≈ 2^{17}`–`2^{27}`) with a single odd prime factor. This is the
concrete object a transfer argument to `P1` must control: a configuration would fail at `P1` only
if its degree-`2^28-1` defect norm were divisible by `P1 ≈ 2^158`. Whether every such norm avoids
`P1` is open — at `n = 2^30` the norm is a product over `2^29` conjugates and is not bounded below
`P1` by size alone, so the `2^a · p^2` structure, not a magnitude bound, is the thing to prove.

## Interpretation

The decay is exactly the §4 heuristic of [p1-mca-half-four-word.md](p1-mca-half-four-word.md),
now confirmed `[C]` on exact instances. A degree-`m` pencil imposes `m-1` conditions on three
monic locators, so the expected number of three-fibre pencils on `μ_n ⊂ F_p` is about
`(#disjoint triples of m-subsets) / p^{m-1}`. For `n = 32`, `m = 7` this is `≈ 8.6·10^{15}/p^6`,
which is `O(10^4)` at `p = 97`, drops below `1` by a few hundred, and is `≈ 10^{-40}` at `2^31`
— in line with the table. `[H]` Extrapolated to the production parameters `n = 2^30`,
`m = 2^28 - 1`, `p = P1 ≈ 2^158`, the expected count is `2^{-150·2^28}`, i.e. a sporadic
three-fibre pencil at `P1` is overwhelmingly unlikely.

**A caveat on "largest admitting prime".** The per-`n` magnitude bound is weak: a minor
`δ_{ij} ∈ Z[ζ_32]` has coefficients bounded by elementary symmetric sums of `7` roots of unity
(`≤ 35`), so each conjugate is `≤ 2·70^2` and `N(δ_{ij}) ≤ 9800^{16} ≈ 2^{212}`; the admitting
prime `p = √(odd part)` is therefore only bounded by `≈ 2^{106}` at `n = 32`. The census tested
four specific large primes (all `0`), but a triple admitting at some untested prime between a few
thousand and `2^{106}` is **not** excluded by size. So "`257`" is the largest *found* admitting
prime, not a proven maximum. At `n = 2^30` the magnitude bound is astronomically above `P1`, so a
magnitude argument is useless there and only the arithmetic of the defect norms can decide `P1`.

**Why this is the right target.** Deciding `M_31` is *equivalent* to a pencil-existence question
over `F_{P1}`: `M_31 = n-4` holds exactly when a four-full-fibre pencil of fibre size `2^28-1`
exists on `μ_{2^30} ⊂ F_{P1}` (that pencil is the four-hole stratum whose existence is failure at
the j=1 count `268,435,458`), and failure at the j=0 count `268,435,457` needs the coupled pair of
three-fibre pencils. Hence `M_31 ≤ n-4` is the best possible *field-independent* bound — it is
attained over some fields (e.g. `n = 16`, `p = 17`, where `μ_16 = F_17^×`) — and no universal
improvement exists; the only question is whether the specific field `F_{P1}` attains it. The
census is exactly the evidence that question needs.

**What this is and is not.** `[C]+[H]` This is strong computational and heuristic evidence that
the first count `268,435,457` is safe (no punctured four-word list over `F_{P1}`), and that
`M_31 = n-4` is not realized. It is **not** a proof: the census is finite, and a single sporadic
pencil at `P1` — however improbable — would not be detected by any small-`n` computation. The
kernel-checked interval `[268,435,457; 313,174,699]` is unchanged.

**Related work.** Lane 08's [circle-walk lemma](fewhead-circle-walk.md) is the archimedean
(characteristic-0) complement of this note: it gives a sharper necessary condition for the same
three-fibre map over `C` and explicitly observes that it *fails over `F_p`* (it uses the
archimedean place). This census and the defect-norm mechanism describe exactly that finite-field
gap — the sporadic configurations the circle walk cannot see — and locate them (small primes only,
in the tested range) with the `2^a·p^2` norm signature. The two together say: over `C` nothing, and
over `F_p` only rare configurations whose admitting prime is the odd factor of a cyclotomic defect
norm.

## Reproducing

- `scripts/probes/p1_mca_half/three_fiber_pencil_census.py N M PMAX` — complete `n = 16` census;
  `--verify N p  e… / e… / e…` checks a named `(p, Z, P, V)` pencil; `--selftest` runs the n=16
  counts and the n=32 p=97 witness.
- `scripts/probes/p1_mca_half/gen_dihedral_reps.py n a` — the **correct** dihedral first-fibre
  representatives for the `n = 32` search.
- `scripts/probes/p1_mca_half/cbsearch_three_fiber.c` — the exhaustive `n = 32` engine
  (compile-time prime); driver recompiles per prime and runs over the dihedral reps.
- `scripts/probes/p1_mca_half/four_from_three.py` — groups three-fibre hits by pencil line and
  reports any four-fibre pencils.
- `scripts/probes/p1_mca_half/defect_norm.py n  Z… / P… / V…` — exact cyclotomic defect norm of
  one configuration (run with `python3 -I`); prints `gcd_{ij} N(δ_{ij})` and its factorization.
- `scripts/probes/p1_mca_half/sample_defect.py n m count [seed]` — samples random triples and
  tabulates defect-norm odd parts (run with `python3 -I`).
