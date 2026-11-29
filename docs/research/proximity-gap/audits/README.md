# Referee audits of the benchmark endpoints

Independent referee reports, one per group of benchmark cells, written on 2026-11-28 against
`origin/main` at `622f3c924`. Each report traces the proof chain behind every endpoint in the
table of [full-prize-review.md](../full-prize-review.md), classifies each link as kernel-checked
Lean, written proof or computation, re-derives the written steps and recomputes the numerics
with exact integers. None of the eight found a mathematical error; they list formalisation gaps
and several documentation errors, which were corrected in the same integration. The per-cell
summary is in [grand-challenge-theory.md](../grand-challenge-theory.md#the-benchmark-cells-n--230).
The auditors' recomputation scripts are in `scripts/probes/audits_2026_11_28/`.

| Report | Cells |
|---|---|
| [2026-11-28-p1-mca-half.md](2026-11-28-p1-mca-half.md) | P1 MCA rate 1/2 |
| [2026-11-28-p1-mca-quarter.md](2026-11-28-p1-mca-quarter.md) | P1 MCA rate 1/4 |
| [2026-11-28-p2-mca-half-quarter.md](2026-11-28-p2-mca-half-quarter.md) | P2 MCA rates 1/2 and 1/4 |
| [2026-11-28-p2-mca-eighth-and-exact.md](2026-11-28-p2-mca-eighth-and-exact.md) | P2 MCA rate 1/8; the three exact MCA cells |
| [2026-11-28-list-half.md](2026-11-28-list-half.md) | list rate 1/2, both primes |
| [2026-11-28-list-quarter.md](2026-11-28-list-quarter.md) | list rate 1/4, both primes |
| [2026-11-28-list-eighth.md](2026-11-28-list-eighth.md) | list rate 1/8, both primes |
| [2026-11-28-list-sixteenth.md](2026-11-28-list-sixteenth.md) | list rate 1/16, both primes |
