# Lane 29 — Formalise Theorem R1 (the list inverse theorem at agreement k+1)

Branch: `claude/pp1216-l29-theorem-r1`

## Why this lane exists

Theorem R1 of `docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md` is the only
case of Step A (the list inverse theorem that lanes 22 and 24 identify as the necessary route to the
list floors) that is proved at all, and only in writing. Lane 18 kernel-checked its one hard
hypothesis: IL_3 (`_S16L18InvolutionLemmaThree.card_chords_le_three_charZero`) and the local step
`card_rawMembers_le_three` (an (e−2)-set of type "other" lies in at most 3 raw members of the list
at agreement exactly k+1, characteristic 0). The rest of R1 — Lemma 3.2 (partial fractions),
Lemmas 3.6–3.7, the double count and the Ramanujan-sum class counts — is not formalised. Lane 28 is
working on agreement k+2; do not duplicate it.

## Tasks

1. Formalise the remaining steps of R1 on top of `card_rawMembers_le_three`, ending in a Lean
   theorem stating the maximal list size at agreement k+1 on μ_{2^ν} over a characteristic-0 field
   (with the product class as the unique maximiser at the thresholds the survey states), against the
   in-tree list definitions. Do it rate by rate if needed; rate 1/2 from n ≥ 64 first.
2. Transfer to `F_p`: state the version for primes above lane 18's exact IL_3 thresholds
   (n = 16: p > 97; n = 32: p > 32,257; n = 64: p > 708,158,977), or the cleanest provable explicit
   bound, and prove it.
3. If any written step is wrong or needs an extra hypothesis, record the counterexample or the exact
   hypothesis.

## Honesty

R1 is a statement at agreement k+1 only. It is not a list bound at the bracket radii and moves no
benchmark integer. State n, rate, agreement and the field in every headline.
