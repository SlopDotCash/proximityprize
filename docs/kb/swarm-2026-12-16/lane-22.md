# Lane 22 — Creative: necessity audit (do the coding targets imply the character-sum wall?)

Branch: `claude/pp1216-l22-necessity-audit`

## Why this lane exists

Every lane aimed at target (C) — lanes 07, 08, 10, 11, 12, 14 — ended at the same wall, and each
refutation says the same thing in a different language: the identities available cannot tell
`F_p` from a field with a proper subfield, where the statement is false. The campaign treats (C)
as an input to (A) and (B). Nobody has asked the converse question at production parameters:

> Do the coding statements (A) or (B), at the radii where the brackets currently stand, **imply**
> a nontrivial bound on Gauss periods or additive energies of `μ_n`?

Either answer is useful. If yes, the targets are at least as hard as a named open problem in
analytic number theory at exponent `θ = log n / log p ≈ 0.12–0.19`, and that should be stated as
a theorem with the exact exponent. If no, the route through (C) is one sufficient route among
others, and the lane should say what weaker arithmetic statement is actually necessary.

## Tasks

1. **Inventory.** List the in-tree converse and equivalence results between the coding
   statements and the energy/period statements (start from `DOSSIER.md`, `frontier.md`,
   `_R390PerFrequencyShadowEnergyConverse.lean` and the modules that consume `DCEnergyBound`).
   For each: direction, exact hypotheses, parameter range, and whether it reaches `n = 2^30`.
2. **Forward constructions.** A large Gauss period or an excess of additive relations is a
   concrete arithmetic object. Try to turn it into a coding object: a word with too many close
   codewords, or a line with too many bad scalars, at an explicit radius. The natural candidates
   are words supported on sums of few cosets, sparse polynomials whose values on `μ_n` are
   controlled by `k`-term relations, and the lane-10 subfield mechanism in an extension field.
   Work out the radius at which each construction bites and compare with the current bracket.
3. **Exact small cases.** For small `n` and swept `p`, compute both sides exactly — the list or
   bad-scalar count at each radius and the energy / maximal period — and test whether primes with
   exceptional arithmetic (the accident primes found by lanes 12, 17, 18) are also exceptional
   for the codes. A clean correlation or a clean absence of one is the main empirical output.
4. **Theorem.** State and prove in Lean the strongest implication the data supports in either
   direction, with explicit parameters. If the honest answer is that (A)/(B) at the bracket radii
   need only a much weaker statement than (C) (for instance a bound at one depth, or for almost
   all dilates), identify that statement precisely.
5. **Consequence for the campaign.** Say which lanes' walls are then necessary and which are
   artefacts of the route.

## Honesty

A reduction is not a proof of either side. Label every claim Lean-proved, probe-backed or
analysis only, and state parameters in every headline.
