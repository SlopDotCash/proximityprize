# Swarm lane 02 (norm-band): running log

Lane goal (Step B of the grand-challenge programme): extend exact list rigidity for
rational / monomial centres below the norm band `r/n > log2(2n)/(2 log2 p)` toward the
pigeonhole threshold. Exact object: let `a_r` be the product of the degree-one primes
`(p, zeta - g^j)` of `Z[zeta_n]` over odd `j <= r`; decide the least `r` for which `a_r`
contains no nonzero element with coefficients in `{-2,..,2}`. Evidence labels: [L] Lean,
[P] written proof, [C] computation, [H] heuristic. Nothing in this log is a closure of a
prize statement.

## Setup / restatement used throughout

`n = 2^nu`, `m = n/2 = phi(n)`, `Z[zeta_n] = Z[X]/(X^m+1)`. `p` prime, `p == 1 (mod n)`,
`g` of order `n` in `F_p`. For odd `j`, the prime `(p, zeta - g^j)` is degree one and
`A = sum_i a_i zeta^i` lies in it iff `A(g^j) == 0 (mod p)`. With `z = #{odd j <= r} = ceil(r/2)`,

```
L_r = { a in Z^m : sum_i a_i g^{j i} == 0 (mod p) for all odd j, 1 <= j <= r },
```

a q-ary lattice of determinant `p^z` (constraints generically independent mod p). Rigidity at
`r` = "`L_r` has no nonzero vector with ell_infinity <= 2". Band on the threshold `z*`, in the
normalized variable `T = z*/m * log2 p` (note `z/m = r/n`):

- pigeonhole (a `{-1,0,1}` vector EXISTS): `T < log2 2 = 1` (crude), i.e. `z < m/log2 p`.
- AM-GM / norm (proves EMPTY, the current norm band): `T > log2(4m)/2`, i.e.
  `z > m log2(4m)/(2 log2 p)`. This is exactly the Hadamard bound on the negacyclic
  multiplication determinant used in `low-degree-center-list-rigidity.md`; it is the current wall.

The unproved band is `1 < T < log2(4m)/2`.

## Live / done

- [C] Built and validated an exact certified SVP probe for `L_r`
  (`scripts/probes/probe_norm_band_svp.py` + sweep). Method: exact q-ary basis of `L_r`,
  BKZ reduction, exhaustive enumeration of all lattice vectors with `ell_2^2 <= W^2 m` (the max an
  `ell_inf <= W` vector can have) — a certified search. Cross-checked against standard-library
  brute force over `{-W,..,W}^m` at `m = 8` (`probe_norm_band_bruteforce.py`; agreement, e.g.
  `z* = 2` at `n = 16, p = 257`, `W = 2`).

- [C] **Main result (2026-12-17): the true rigidity threshold is the first-moment / counting
  bound, not the AM-GM norm band.** Note:
  [norm-band-first-moment.md](norm-band-first-moment.md). Data: `scripts/probes/norm_band_sweep.tsv`
  (384 certified cases, `m in {8,16,32}`, primes `2^8..2^64`, `W in {1,2}`).
  - In the normalized variable `T = (z*/m) log2 p`, the least rigid `z*` satisfies
    `z* = round(z_fm)` with `z_fm = m log2(2W+1)/log2 p`, and `|z* - z_fm| <= 1` in **384/384**
    cases. Mean `T*` (restricted to `z* >= 4`): **1.62 for W=1** (target `log2 3 = 1.585`),
    **2.39 for W=2** (target `log2 5 = 2.322`). Both are **flat in m**; the AM-GM threshold
    `T_AMGM = (log2 m)/2 + log2 W` grows (m=16 -> 3.0, m=32 -> 3.5 for W=2) and is never
    approached. So AM-GM / Hadamard overshoots by `~(log2 m)/2` in the exponent; the lattice of
    `z` consecutive primes is "random-like" for the `ell_infinity` box problem.
  - [P] Negacyclic BCH weight floor proved and verified (`--check-bch`): any nonzero `a in L_r`
    (nonzero mod p) has Hamming weight `>= z+1` (Vandermonde minor argument; designed distance of
    the negacyclic BCH code with zeros `g, g^3, .., g^{2z-1}`). Honest limit: this does NOT beat
    AM-GM for existence — it permits a `+-1` weight-`(z+1)` word; the small-coefficient lift is
    ruled out by counting, not weight.
  - Consequence (conjectural at production length): structured-centre list rigidity should extend
    from the proved band `r/n > log2(2n)/(2 log2 p)` (0.0605 at p=2^256) down to the tight
    first-moment line `r/n > log2(2W+1)/log2 p` (0.0062-0.0091 at p=2^256), a factor ~7-10, and the
    sponsor attack threshold `r/n = 2/256` (T=2.0) lies essentially AT this true boundary.
  - Commit: see PROGRESS.md entry 2026-12-17.

## Dead for this lane (do not retry)

- AM-GM / Hadamard / Minkowski single-element size: loose by `(log2 m)/2`; cannot reach below
  `T_AMGM`. (Confirmed by the data; also the referee verdict for the two-prime case.)
- Negacyclic BCH / Roos / Hartmann-Tzeng weight bounds alone: give a Hamming-weight floor only,
  which permits `+-1` minimum-weight words; wrong currency for the existence question.
- Mason-Stothers / abc on the two-divisor form `Z_A - Z_B` (equal top-`r` coefficients): vacuous,
  yields only `r <= n - 2` (consistent with DISPROOF_LOG C19).

- [C] **Robustness of the floor (2026-12-17):** `z*`-distribution over 840 primes `p==1(mod 32)`,
  `m=16`, size ranges `2^12..2^24` (`probe_norm_band_zstar_dist.py`, `norm_band_zstar_dist.txt`).
  `z* - round(z_fm) in {0 (721), +1 (119)}`, never `-1`, **zero** cases `>= +2`. No prime (incl.
  near-Fermat) shifts the list floor: structured rigidity never fails more than one granular step
  from the counting line, and is always at least as rigid as it. Surplus probe: count/first-moment
  ratio in `[0.75, 1.32]`, mean `0.993`; single-prime surpluses too small to move `z*`.

## Relation to lane 15 (wild-padic) — same object, complementary

- Lane 15 landed `digit-rigidity-generalized-fermat.md` the same day: a [P] carry proof that at
  generalized Fermat primes `p = g^m+1` the threshold is an absolute constant (`ell_inf >= z+1` for
  `g=2`), plus a dual-certificate Prop 5 showing known methods reach only the norm band at a general
  prime. My note cross-references it; the shared conclusion (truth = first moment; no method below
  the band except at Fermat primes) is in both.
- **Observation for lane 15 (their [H] on the descent):** the generalized-Fermat form is preserved
  under the 2-adic descent — level `N` modulus `p = g^m+1` descends to level `N/2` with modulus
  `(g^2)^{m/2}+1`, again generalized Fermat. So the carry/antipodal input is available at every
  level of the tower, which is what their descent needs. Worth checking the in-tree descent accepts
  the antipodal statement as input (not a norm-size condition) to close their [H].

## For other lanes

- The referee verdict's "an unramified pencil forces conditions at only two primes, so norm size
  is hopeless" does NOT apply to this lane: consecutive power sums put one small element in
  `z = Theta(r)` consecutive primes, so the lattice `L_r` genuinely has `z` conditions. This is the
  structural difference flagged in the brief; the pigeonhole obstruction of the verdict is for the
  two-prime case.

(Report tables appended below as results land.)
