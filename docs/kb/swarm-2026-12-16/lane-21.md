# Lane 21 — Creative: extension fields with the smooth domain in the base field

Branch: `claude/pp1216-l21-extension-field-base-domain`

## Why this lane exists

The repo's route to targets (A) and (B) runs through target (C): square-root-scale
cancellation of Gauss periods of `μ_n` in a **prime** field `F_p` with `p ≈ 2^159`, where
`n = 2^30 = p^{0.19}` is far below the `√p` threshold at which the classical bound
`|Σ_{x∈μ_n} e_p(ax)| ≤ √p` says anything. The repo's two designated primes have the shape
`2^30·m + 1` with `m ≈ 2^128`.

Deployed systems do not use such fields. They use an extension `F_{p^e}` of a small prime field
(`p ≈ 2^31` or `2^64`, `p^e ≥ 2^128`) with the smooth domain inside the **base** field. Two facts
then pull in opposite directions, and nobody in this campaign has worked out which one governs
the prize statements:

1. Lane 10 (`_S16L10FunctionFieldSubfieldWall.lean`): for characters of the big field that are
   trivial on the base field, the period of a base-field subgroup has **no** cancellation at all.
   So target (C), read literally over `F_{p^e}`, is false.
2. Inside the base field the subgroup is **thick**: `n = 2^30 ≈ p^{0.47}` for a 64-bit prime and
   `n = 2^27 ≈ p^{0.87}` for a 31-bit prime. For `n > √p` the classical bound `√p` is nontrivial
   and unconditional, and near `n ≈ p` it is square-root cancellation. A Reed–Solomon code over
   `F_{p^e}` with evaluation points in `F_p` is the base-field code tensored up, so words and
   lines over the big field are interleaved words over the small one.

## Tasks

0. **What the targets allow.** From the exact text of the challenge (ABF26 and the repo's
   contract documents under `docs/research/proximity-gap/`), determine whether extension fields
   with a base-field domain are in scope for (A) and (B), whether the field is the prover's
   choice, and why the repo fixed prime fields. Quote the text. (Lane 20 is doing a quantifier
   check for a different purpose; read its report if it exists and do not duplicate it.)
1. **Which characters the route needs.** Trace where the Gauss-period bound enters the repo's
   chain from (C) to the MCA and list statements (start from `DOSSIER.md`, `frontier.md` and the
   BGK / DC-energy modules). For a domain in the base field, decide whether the quantity that
   must be small is a sum over characters of the big field (then fact 1 kills the route), of the
   base field (then fact 2 may prove it), or a mixed object. Do this exactly, in the repo's own
   definitions.
2. **If the base-field object governs:** work out what the classical bound gives. State and
   prove (Lean, against the in-tree `eta` / energy definitions) the Gauss-sum bound for a
   subgroup of `F_p^×` and the resulting moment or energy bounds, and evaluate them at
   `(p, n) = (2^64 − 2^32 + 1, 2^30)`, `(2^31 − 2^27 + 1, 2^27)`, `(2^31 − 1` with a circle-group
   domain if relevant`)`. Say which of the repo's walls they discharge and with what loss against
   the square-root target.
3. **If the big-field object governs:** turn fact 1 into coding theory. Either construct an
   explicit bad instance (a line or a word over `F_{p^e}` with base-field domain whose number of
   bad scalars or close codewords exceeds what the prime-field heuristic predicts), verified by
   exhaustive computation in small cases (`p` swept, `e = 2, 3`), or prove that the interleaving
   structure makes the code immune and the obstruction lives only in the proof route.
4. **Brackets.** Whatever the answer, state what it implies for the first-failure brackets of
   (A) and (B) for extension fields with base-field domains at production size, separately from
   the prime-field brackets, and whether known results (interleaved-code list decoding, the
   unique-decoding and Johnson-range proximity gaps, the near-capacity counterexamples) already
   pin the answer there.

## Honesty

A result for an extension field is not a result for the repo's prime fields, and conversely.
State the field in every headline. Label every claim Lean-proved, probe-backed or analysis only.
