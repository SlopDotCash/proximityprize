# Swarm lane 09 (tower-induction): running log

Lane goal: a safety induction along the 2-power tower that carries a joint invariant for lists,
bad scalars and one-of-two fibre agreements (no-go map S3), or a proof that no invariant of a
stated shape can be fold-monotone. Evidence labels: [L] Lean, [P] written proof, [C] exact
computation, [H] heuristic. **Nothing in this log closes a prize cell.**

## State (2026-12-17)

Result note: [tower-one-fold-conjugate-collinearity.md](tower-one-fold-conjugate-collinearity.md).

| Item | Status | Evidence |
|---|---|---|
| Exact one-fold recursion in norm form: `agr = 2|D| + |E|`, single fibres are isotropic vectors of `N_y = d_e² - y d_o²` | Recorded. Exact, hence circular (K5); used as the frame for everything below. | [P] note §1 |
| Reverse even-direction collapse in the unique band `2t ≥ n + 2κ` | Proved against the real `explainableScalars`. Sharp at `t = h + κ - 1`. | [L] `EvenDirectionCollapseUniqueBand.lean`; [C] `probe_tower_even_collapse.py` |
| Fold-profile blindness: every quantity built from constant folds and the interleaved pair is `GL_2(F)`-invariant, the level-`n` list is not | No-go for FRI-style invariants. | [P] note §2; [C] probe part B |
| Conjugate collinearity: for an even line and `8κ + 3j ≤ h + 6` (`t = h + κ - j`), three excess scalars have explaining polynomials collinear up to `P ↦ P(-X)` | Algebraic core in Lean; wrapper from `explainableScalars` written only. | [L] `EvenLineConjugateCollinear.lean`; [P] note §3; [C] probe part A |
| Excess list of an even word is one conjugate pair when `t > h/2 + 3κ - 2`, so `L_h(g, ⌈t/2⌉) ≤ L_n(g∘sq, t) ≤ L_h(g, ⌈t/2⌉) + 2` | Uniqueness up to conjugation kernel-checked in point-set form (not through `ReedSolomon.code`); the list-size inequality is written. Inside Johnson (BCIKS20 already covers the radius on `μ_n`). | [L] `excess_list_conj_unique`, `conj_unique_of_sections`; [P] note §3.3 |
| Two-sided fold law for even lines in that band: `|I_h(⌈t/2⌉)| ≤ |I_n(t)| ≤ |I_h(⌈t/2⌉)| + 2(n - t + 1) +` jointly explained scalars | Written proof. Band is wider than the unique band only for `ρ < 1/8`; never reaches Johnson. | [P] note §3 |

## What died and why (do not repeat)

- **Invariants made of constant-fold data** (distances, lists, bad scalars of `f_e + α f_o`,
  correlated agreement of `(f_e, f_o)`): `GL_2(F)`-invariant, so blind to the list at level `n`.
  The map `(f_e, f_o) ↦ (f_e, c f_o)` moves `X^{k+2} + aX^{k+1} + bX^k` between subset classes
  `(e_1, e_2) = (-ca, b)` of very different sizes. "MCA is fold-stable" is of this kind and does
  not give an induction for lists or MCA at level `n`.
- **Double fibres alone**: `|D| ≥ t - h` gives the 2-interleaved base problem at relative radius
  `2δ`; useful only inside unique decoding. That is the unique-band theorem.
- **Weight-enumerator / MacWilliams for the folded pair code** (direction (c) of the brief):
  filtered by no-go map §8, question 1 (counts and enumerators are capped at Johnson); not run.
- **Norm descent as a rate trade**: `N(f - P) ∈ N(f) + W_f + RS[μ_h, 2κ]` puts the level-`n` list
  inside a level-`h` list for a linear code of rate up to `4ρ` at the same agreement fraction.
  Worse than the original problem.
- **Three-wise Johnson on the base witness sets**: extends "most triples are conjugate-collinear"
  to `t/n > ρ^{1/3} + ρ/2`, above the Johnson agreement `√ρ` for every rate.
- **Coset-structured extremal configurations as the target of a potential function for lists**:
  at agreement `k + 1` the extremal list is the product class, which has no member made of full
  antipodal fibres (`probe_tower_even_collapse.py` part C: 0 of 17,678,835 at `n = 32`, `e = 15`).
  For lists the pigeonhole class at `m = 1` and the coset classes at `m > 1` have the same
  first-order threshold; a potential that is tight only on coset unions is not tight on the
  extremal lists.

## Live

- Settled: the excess in the band is not `O(j)`. For `κ ≥ 2` the per-class count `n - |G|` is
  attained (note Remark 3.4, probe part C); for `κ = 1` the largest count found is `2j`.
- Lean wrapper from `explainableScalars` to `conj_collinear_of_sections` and
  `conj_unique_of_sections` (routine; the cores are done).
- An interpolation argument for the conics `Z² - 2P_e Z + P_e² - Y P_o²` (the norm of `Z - P`)
  would extend 3.1–3.3 to the Johnson agreement, but BCIKS20 already gives that radius on `μ_n`
  directly, so this is not a route to a new integer.
- Not found: any use of single fibres that is not a statement about an arbitrary subset of
  `μ_n` meeting each fibre once. The fold structure acts only through double fibres, whose
  density `2τ - 1` is below the rate once `τ < (1 + ρ)/2`. This is the precise form of the
  obstruction to a cross-level paired induction (O14').

## First-moment comparison for pulled-back words [H]

For a word `g ∘ sq` the expected number of excess explaining polynomials with no double fibre is
`E_1 = C(h, t) 2^t / q^{t - 2κ}` (choose the base set and the section; `t - 2κ` conditions). The
expected base list at agreement `t/2` is `B_1 = C(h, t/2) / q^{t/2 - κ}`. Since
`2H(x/2) ≥ H(x) + x` on `[0, 1]`, `E_1 ≤ B_1²` to first order, and at the radius where `B_1`
reaches a budget of size `q^{o(1)}·poly` one has `E_1 ≤ B_1`. So the pigeonhole counts are
consistent with a list fold law `L_n(g ∘ sq, t) ≤ 2·L_h(g, t/2)` near the first-failure radius,
and with "lifted lists dominate on lifted words". This is a heuristic about first moments, not a
bound; proving it beyond the band of Proposition 3.3 is a list-decoding statement for the
punctured codes `RS[μ_n, 2κ]|_{σ(μ_h)}` over all sections `σ`, which has no fold structure.

## Depth `m = 2^r` [P sketch, not written out]

For `g ∘ (x ↦ x^m)` the argument of Proposition 3.3 gives: two explaining polynomials whose base
witness sets meet in more than `m(mκ - 1)` points are equal up to `X ↦ ωX`, `ω ∈ μ_m` (take the
product over `ω` of the norms of `P_1(X) - P_2(ωX)`). The band requires `ρ < 1/m²` roughly and
is empty for the benchmark rates once `m ≥ 4`. Not pursued.

## Commits on `origin/main`

- `785cd88e76`: `EvenDirectionCollapseUniqueBand.lean`, `EvenLineConjugateCollinear.lean`, both
  probes, the fold note, this log.
- `f90a89c3af`: log update (first-moment comparison, depth-`m` remark).
- The commit after that adds `excess_list_conj_unique` (point-set form of Proposition 3.3).

## Notes for other lanes

- Lane 04 (mca-from-lists), lane 11: for a pulled-back line, excess bad scalars in the band come
  in at most two classes, each on a single affine line of cover codewords (up to conjugation).
- Lane 06 (attack-ceilings): at `κ = 1` the boundary of the band is attained exactly when `μ_n`
  has `ζ_1 + ζ_4 = ζ_2 + ζ_3` with pairwise distinct squares. Additive quadruples of `μ_n` in
  thin fields are the source of non-collinear excess triples.
