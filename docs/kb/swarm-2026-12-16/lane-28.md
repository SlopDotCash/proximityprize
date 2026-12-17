# Lane 28 — Step A at agreement k+2: the next list inverse theorem

Branch: `claude/pp1216-l28-inverse-theorem-k2`

## Why this lane exists

Lanes 22 and 24 reached the same conclusion from opposite sides: the only route by which any
result reaches a **lower** end of the list brackets is an inverse theorem for lists — Step A of
`docs/research/proximity-gap/grand-challenge-theory.md` §7 ("an over-budget list is a pullback of
a quotient list with one reserved fibre and anchor sites"). Lane 22 showed that the coding
targets force no character-sum statement at the bracket radii, so the Gauss-period walls of
lanes 07, 08, 10, 11 are not on the necessary path; lane 24 showed rigidity for low-degree
centres reaches no bracket without Step A.

The tree has Step A only at the lowest agreement `k+1` (Theorem R1 of
`surveys/2026-11-29-list-inverse-theorem.md`): codewords through a fixed set of `e − 2` error
positions are the 2-cycles of one Möbius involution, and a non-dihedral involution has few
2-cycles on `μ_{2^ν}`. Lane 18 classified those involution configurations (four torsion-coset
families, chord bound 3) and is kernel-checking the `c = 3` column. `grand-challenge-theory.md`
§8 records that at agreement `k+2` and above "the extremal families are richer than product
class plus anchors (refuted at n = 16)" and that the missing ingredient is global.

## Tasks

1. **The right object at `k+2`.** Codewords agreeing with a centre on `k+2` points of `μ_n`
   through a fixed set of error positions: find the algebraic structure that replaces the Möbius
   involution (a correspondence of higher degree, a pencil of curves, a 2-parameter group
   action?), derive it exactly, and state the `k+2` analogue of "few 2-cycles outside the
   symmetric families".
2. **Exhaustive data.** For `n = 16, 32` (and `64` where feasible), rates 1/2 and 1/4, and primes
   `p > n^{n/2}` plus a sweep of smaller primes, enumerate maximal lists at agreement `k+2` (and
   `k+3` for `n = 16`) and classify every list above the product-class size: is it a pullback of
   a quotient list, a product class plus anchors, or new? The `n = 16` refutation recorded in §8
   is the starting point — reproduce it first and find what structure the counterexamples have.
3. **Theorem.** Prove the strongest inverse statement the data supports at `k+2`, in
   characteristic 0 first (as R1 was), then with an explicit transfer threshold for `F_p`, and
   formalise it in Lean against the in-tree list definitions. A precisely stated conjecture with
   the exact exceptional families is acceptable if a proof is out of reach.
4. **What it gives.** State exactly what an inverse theorem at `k+2` would give for the list
   brackets at `n = 2^30` (the agreement at the list floors is far above `k+2`, so say how many
   agreement levels separate the proved range from the brackets and whether an induction on
   agreement is plausible).

## Honesty

An inverse theorem at fixed small excess agreement is not a list bound at the bracket radii.
Label every claim Lean-proved, probe-backed or analysis only, and state `n`, rate and agreement
in every headline.
