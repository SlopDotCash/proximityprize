# Lane 27 — Formalise one written prime-field floor end to end

Branch: `claude/pp1216-l27-written-floor-formalisation` (based on `origin/main`)

## Why this lane exists

Lane 19's audit of `main` found that every production floor raised by a written argument in the
audited range has replays that pass but no Lean theorem stating an `epsMCA` or `Lambda` bound:
the attached Lean files prove arithmetic and counting lemmas only. The written floors sit above
the Lean floors by 10.1M–12.4M errors (MCA) and 6.4M–9.1M (list). The synthesis lane ranks
formalising them as the only lead that narrows the prime-field bracket table (`NEXT.md` lead 2;
prior about 15% per rate, lower at half rate because of a recorded geometric gap).

## Tasks

0. **Do not duplicate.** A parallel session pushes floor work to `main` continuously. Before
   anything else, read the newest commits on `origin/main`, the lane-19 report
   (`docs/kb/swarm-2026-12-16/reports/lane-19.md`) and `full-prize-review.md`, and pick the one
   cell whose written floor is closest to a full Lean proof and is not being formalised on `main`
   right now. Prefer a low rate (1/16 or 1/8) over half rate. Record the choice and why.
1. **Map the gap.** For that cell, write down the written argument step by step (the note it lives
   in, each lemma it uses) and mark each step: already a Lean theorem (name it), an arithmetic
   lemma in Lean that does not yet state the bound, or prose only.
2. **Close the gap.** Prove the missing steps in Lean against the in-tree definitions, ending in a
   theorem of the same shape as `PositiveJetCoverMca.production` or the `FlagBls*` brackets:
   `written floor ≤ e` for the `mcaAnswer` (or list answer) at every prime `P_BLS ≤ p < 2^256`.
3. **If a step is false or not provable as written,** produce the counterexample or the exact
   missing hypothesis, and the largest floor that is provable — that is also a result.

## Honesty

A floor is not a closure; every cell stays a bracket. Label every claim Lean-proved, probe-backed
or analysis only, and never describe a partial formalisation as the floor.
