# Lane 20 — Creative: almost-all-primes bounds and per-prime certificates

Branch: `claude/pp1216-l20-almost-all-primes`

## Why this lane exists

Every route tried so far aims at a bound that holds for **every** prime `p ≡ 1 (mod n)`.
Lane 10 showed the wall statement is false in the extension-field analogue, so a proof has to
use that `p` is prime; lane 07 showed that pair-level and incidence inputs cannot close depth
five at `n = 2^30`. Two weaker kinds of statement have not been tried:

1. **Almost all primes.** For all but an explicit tiny proportion of primes `p ≡ 1 (mod n)` in a
   dyadic range `[P, 2P]`, the additive energies of `μ_n ⊂ F_p` obey the required budget.
2. **Certificates.** An efficiently checkable property of a specific prime that implies the
   budget, together with an explicit prime that has it.

Check `docs/research/proximity-gap/` (no-go map, DISPROOF_LOG, frontier, dossier) first: if either
kind of statement is already recorded as tried, start from what is there.

## The basic mechanism (integrator's estimate — verify every line before relying on it)

Let `T_k(p)` be the number of `(x, y) ∈ μ_n^k × μ_n^k` with `Σ x_i = Σ y_i` in `F_p`. Fix a
primitive `n`-th root `ω` mod `p`. A tuple gives the integer polynomial
`A(X) = Σ X^{a_i} − Σ X^{b_i}`, and the relation holds mod `p` iff `A(ω) = 0`. If `A` is not
divisible by `Φ_n = X^{n/2} + 1` over `Z` (the relation is *exceptional*), then
`R = Res(A, Φ_n)` is a nonzero integer with `|R| ≤ (2k)^{n/2}`, and `p^j | R` where `j` is the
number of primitive roots mod `p` at which `A` vanishes. Hence, summing over primes
`p ≡ 1 (mod n)` in `[P, 2P]` and over the `n/2` primitive roots,

    Σ_p (n/2) · E_k(p)  ≤  n^{2k} · (n/2) · log(2k) / log P,

where `E_k(p)` is the number of exceptional tuples (the count is the same for each primitive
root). There are about `2P / (n log P)` such primes, so the **average** of `E_k(p)` is at most
about `n^{2k+1} log(2k) / (2P)`: the heuristic count `n^{2k}/p` with a loss of a factor about `n`.

Lane 07 states the depth-five budget as `T_5 ≤ 2^{235.8} = n^{7.86}`. At `k = 5`, `n = 2^30`,
`P = 2^158` the average above is about `2^{330} · 3.3 / 2^{159} ≈ 2^{173}`, so by Markov the
proportion of primes in the range that violate the depth-five budget would be at most about
`2^{-62}`. If this is right it is an unconditional production-scale depth-five statement of a
kind the repo does not have. It is not a statement about any particular prime.

## Tasks

0. **Quantifier check.** Find the exact text of the three targets (ABF26 and the repo's
   contract documents) and report how the field is quantified in each: every field, a field of
   the prover's choice, a fixed list. Say plainly what an almost-all or a per-prime statement
   would and would not settle.
1. **Verify the mechanism** on exact data: for small `n` (16, 32, 64) and all primes
   `p ≡ 1 (mod n)` in several dyadic ranges compute `E_k(p)` for `k = 2, 3` exactly and compare
   the average and the tail with the resultant bound. Find the sharp form of the bound
   (Mahler measure instead of `(2k)^{n/2}`, multiplicity from repeated tuples, symmetries).
2. **Depth ledger.** For each depth `k` used by the repo's ledger (G98 / G103 and successors),
   compute the budget and the averaged bound at `P = 2^158 … 2^256` and tabulate the exceptional
   proportion. Identify the first depth where averaging stops working and say why (the budget
   there needs the asymptotic `T_k ≈ n^{2k}/p`, not an upper bound with a constant).
3. **Past the first failing depth.** Second moment over `p` (pairs of exceptional tuples sharing
   a prime), a large-sieve inequality for the linear forms `v ↦ Σ v_j ω^j`, or the literature on
   almost-all-moduli bounds for sums over subgroups (Konyagin–Shparlinski, Bourgain,
   Bourgain–Konyagin–Shparlinski, Kerr, Shkredov and co-authors). Record explicit exponents at
   `n = p^{0.12 … 0.19}` and whether any of them reaches the full requirement.
4. **Certificates.** Is there a property of a single prime, checkable in time polynomial in `n`
   and `log p`, that implies the depth-`k` budget? Candidates: absence of short vectors of a
   prescribed shape in the lattice `{v ∈ Z^{n/2} : Σ v_j ω^j ≡ 0 (mod p)}` (LLL / BKZ give
   lower bounds on the shortest vector only up to an exponential factor — quantify), a transference
   bound from the dual lattice, or a sieve over the `2`-power tower. A negative answer with a
   reason is a result.
5. **Lean.** Formalise the averaged bound for general `k` as far as the substrate allows
   (resultant or norm form), with the depth-five numerical corollary as a separate theorem whose
   statement makes the "all but a proportion" quantifier explicit.

## Honesty

An almost-all statement is not a proof of any target for a given field and must never be
reported as one. Label every claim Lean-proved, probe-backed or analysis only.
