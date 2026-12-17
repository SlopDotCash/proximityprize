# The characteristic-0 answer table (S1): a model and a cell-by-cell transfer conjecture

Lane 14 (recon-contract), 2026-12-17. This is deliverable S1 of the no-go map
(`surveys/2026-11-27-no-go-map.md`, item S1): for each open benchmark cell, the first failing
count when `μ_n` is the group of complex `n`-th roots of unity at the same integer budget, and
the transfer conjecture cell by cell.

**This is a model, not a theorem.** It is labelled as such throughout. Nothing here is
kernel-checked. The assembling probe is `scripts/probes/s14_char0_answer_table.py` (exact integer
arithmetic, `--self-test` and `--table`). Evidence labels: [L] kernel-checked in tree, [P]
written proof in tree, [C] exact computation, [H] heuristic/model.

## 0. Why a characteristic-0 table is worth having

The open benchmark cells are intervals `[lower, upper]` at `n = 2^30` over the two benchmark
primes `P1` (budget `B = n = 2^30`) and `P2` (budget `B = 2n = 2^31`). The lower ends are proved
safe; the upper ends have an explicit attack. The gap is the transfer wall: whether a
construction or rigidity statement that holds over `ℂ` (or `ℚ(ζ_n)`) still holds in `F_p` at
`n = 2^30` (`surveys/2026-11-28-transfer-*`, verdict in `-transfer-wall-verdict.md`). Pinning the
answer over `ℂ` separates two questions the window conflates:

- **the geometry** — what rational-map / pencil / anchor configurations exist among the complex
  roots of unity, which is a question of cyclotomic geometry with no prime in it; and
- **the arithmetic** — whether `F_p` has an *extra* failing configuration below the complex
  answer, created by an accidental identity (`p ∣ N(α)` for a cyclotomic integer `α`), which is
  the only thing that can separate `F_p` from `ℂ`.

Fixing the complex answer converts each open interval into a single conjectured integer plus a
single named statement (the transfer statement) whose proof would close the cell in `F_p`.

## 1. The model rule and its two supports

**Model rule [H].** Over `ℂ` (equivalently over `ℚ(ζ_n)`, or over any field of characteristic 0
containing the `n`-th roots of unity), the first failing count of each cell is the value of the
**best characteristic-free structured attack** — the same construction that gives the upper
endpoint of the `F_p` window.

Two facts support the rule.

**(1a) The recorded attacks are characteristic-free, so they persist over `ℂ`.** Every upper-
endpoint construction in the tree is built from the roots of unity and cyclotomic integers and is
stated "on every smooth domain / injective grid, in characteristic zero or above `2^{…}`":

- MCA upper ends are pullbacks of head configurations on `μ_8` or `μ_16` (the MCA threshold-law
  LP, `surveys/2026-11-28-mca-threshold-law.md`): four collinear septic heads on `μ_16` (P1 1/2),
  the `μ_16` cubic pencil (P1 1/4), the `μ_8` Lagrange sextet (P2 1/2), the `μ_16` planar quartet
  (P2 1/4), three collinear plus one transverse head (P2 1/8).
- List upper ends are reserved-fibre / product-class / anchor-congruence / adjacent-anchor
  allocations (`new-quotient.md`, `quarter-six-anchors.md`, `adjacent-anchors.md`,
  `reciprocal-pole-eighth.md`): all "available over any field with a smooth grid of this length".

A pullback `x ↦ x^{n/n₀}` of a complex configuration on `μ_{n₀}` is a complex configuration on
`μ_n`, so each attack exists over `ℂ` and gives the **same count**. Hence over `ℂ` the cell fails
**at or below** the window's upper endpoint.

**(1b) The sub-attacks that would fail earlier are excluded over `ℂ`.** For the two first-prime
MCA cells the configuration that would make the *lower* step fail needs a rational map with three
disjoint totally split fibres of a fixed degree `d` on `μ_{2^30}` — a "split pencil". The in-tree
classification [P] (`dyadic-three-fiber-descent.md`, `DyadicThreeFiberDescent`) proves such a map
exists over `ℂ` only when the **odd part of `d` is at most 9**. The lower steps need:

| cell | lower step | degree `d` | odd part | split pencil over `ℂ`? |
|---|---|---:|---:|---|
| P1 MCA 1/2 | `268,435,457` | `2^28 − 1 = 268,435,455` | `268,435,455` | no (odd part ≫ 9) |
| P1 MCA 1/4 | `447,392,428` | `2^28 − 2 = 268,435,454` | `134,217,727` | no (odd part ≫ 9) |

[C, confirmed in the probe]. The same point is in the MCA threshold-law report: "268,435,457
would need a pencil of degree `2^28-1`, and 447,392,428 a pencil of degree `2^28-2`; neither
degree has odd part 1 or 3, so both steps become safe" over `ℂ`. So over `ℂ` nothing fails at the
lower end, and the first failure sits at the structured attack — the upper endpoint. The
list cells have the analogous support from the characteristic-0 list inverse theorem at agreement
`k+1` (`surveys/2026-11-29-list-inverse-theorem.md`, Theorem R1: product class is the unique
maximal list, proved over `ℂ`), which excludes earlier non-product failures there.

**What is NOT proved, and why this stays a model.** Supports (1a)/(1b) do not prove that the
structured attack is *optimal* over `ℂ` at production length. The characteristic-0 optimality
statements are proved only at agreement `k+1` (Theorem R1) and at small quotient lengths
(`cubic-benefit-char0.md`: the MCA cubic-benefit instance is proved for `n₀ ≤ 32` at rate 1/4,
`n₀ ≤ 64` at rate 1/8, and at `n₀ = 64` reduces to the single profile `(14,13,13)`). At `n = 2^30`
an intermediate complex configuration failing between the lower end and the attack is not
excluded. So the complex answer is a conjecture, pinned at the upper endpoint by the best known
construction, with the lower-step exclusion proved and full optimality open.

## 2. The table

`n = 2^30`; `P1` budget `2^30`, `P2` budget `2^31`. "char-0 model" is the conjectured complex
first-failing count = the window upper endpoint. All sixteen benchmark cells shown; the three
exact cells are closed in `F_p` and the complex answer equals the `F_p` answer there.

| cell | `F_p` window | char-0 model [H] | char-0 config | transfer conjecture |
|---|---|---:|---|---|
| P1 MCA 1/2 | [268,435,457; 313,174,699] | **313,174,699** | four collinear septic heads, `μ_16` | `F_p = ℂ` |
| P1 MCA 1/4 | [447,392,428; 480,946,859] | **480,946,859** | three collinear heads, `μ_16` cubic pencil | `F_p = ℂ` |
| P1 MCA 1/8 | 536,870,912 (exact) | 536,870,912 | — (exact, `= N/2`) | closed; `F_p = ℂ` |
| P1 MCA 1/16 | 536,870,912 (exact) | 536,870,912 | — (exact, `= N/2`) | closed; `F_p = ℂ` |
| P2 MCA 1/2 | [313,965,901; 380,283,564] | **380,283,564** | six cyclic Lagrange cubics, `μ_8` | `F_p = ℂ` |
| P2 MCA 1/4 | [535,815,532; 553,648,129] | **553,648,129** | planar cubic quartet, `μ_16` | `F_p = ℂ` |
| P2 MCA 1/8 | [671,088,640; 679,477,248] | **679,477,248** | 3 collinear + 1 transverse head | `F_p = ℂ` |
| P2 MCA 1/16 | 715,827,882 (exact) | 715,827,882 | — (exact) | closed; `F_p = ℂ` |
| P1 list 1/2 | [319,373,769; 500,520,279] | **500,520,279** | reserved-fibre / product class, `s*=64` | `F_p = ℂ` |
| P1 list 1/4 | [540,186,852; 771,728,657] | **771,728,657** | negative-doubling, `s*=64` | `F_p = ℂ` |
| P1 list 1/8 | [707,327,427; 920,649,729] | **920,649,729** | 16-anchor congruence, `s*=128` | `F_p = ℂ` |
| P1 list 1/16 | [819,801,883; 989,855,734] | **989,855,734** | adjacent anchors, `s*=128` | `F_p = ℂ` |
| P2 list 1/2 | [321,048,806; 502,025,926] | **502,025,926** | reserved-fibre / product class, `s*=64` | `F_p = ℂ` |
| P2 list 1/4 | [549,755,814; 771,741,384] | **771,741,384** | six-anchor census, `s*=64` | `F_p = ℂ` |
| P2 list 1/8 | [709,206,475; 921,814,814] | **921,814,814** | 16-anchor congruence, `s*=128` | `F_p = ℂ` |
| P2 list 1/16 | [820,050,001; 989,855,741] | **989,855,741** | adjacent anchors, `s*=128` | `F_p = ℂ` |

The "Conjecture E / threshold-law refutations" recorded in `grand-challenge-theory.md §8` are
**not** `ℂ`-vs-`F_p` separations: they replaced one characteristic-free construction with a
stronger characteristic-free one (e.g. negative-doubling beating the first product-class guess at
quarter rate, the two rank drops at P2). Both the old and the new constructions are complex, so
they move the `ℂ` answer and the `F_p` answer together; the table's upper endpoints already
include them.

## 3. The single statement that would prove each row

Two statements, one per direction, cover the whole table.

**(A) The complex optimality statement (pins the `ℂ` column).** For each cell: *no complex
rational-map / anchor configuration on `μ_{2^30}` produces a bad-scalar count (resp. list size)
above `B` at any count below the tabulated attack.* For the MCA cells this is the **cubic/
few-head benefit bound over `ℂ` at production length** — proved for quotient length `≤ 32`
(rate 1/4) / `≤ 64` (rate 1/8) in `cubic-benefit-char0.md`, where at `n₀ = 64` it reduces to the
single profile `(14,13,13)`; extending that profile bound to `n = 2^30` is the missing step. For
the list cells it is the **inverse theorem at gap `2/s*`** (`surveys/2026-11-28-structured-
profile.md`, Step A), proved over `ℂ` only at agreement `k+1` (Theorem R1).

**(B) The transfer statement (pins `F_p = ℂ`).** For each cell: *`F_p` has no failing
configuration below the complex answer that `ℂ` does not have* — equivalently, no accidental
identity `p ∣ N(α)` for a cyclotomic integer `α` of the relevant shape creates an extra
over-budget configuration in `[lower, attack)`. The transfer-wall reports
(`surveys/2026-11-28-transfer-{identities,norms,point-counting}.md`,
verdict `-transfer-wall-verdict.md`) prove this **cannot** follow from a characteristic-free
argument, a norm-size bound, or per-component point counting, and measure small violations: at
`n = 64` the per-prime list counts exceed the complex counts by 11 (`P1`) and 54 (`P2`)
configurations out of 764,544 [C, O134], each explained by `p ∣ N(α)` for a lattice vector of
`L¹`-norm 14–18. So the honest status of column "transfer conjecture" is: **`F_p = ℂ` is
expected but can fail by a few counts**, and the measured `n = 64` gap bounds the plausible slack
(a handful of configurations, i.e. the first failure in `F_p` could be a few errors below the
complex answer, not far below it).

## 4. The one cell that is already a theorem shape over `ℂ`

P1 MCA 1/4 is nearest to a complete `ℂ` answer. `CarbonMCAP1QuarterCubicInterval` [L] proves that
on `[447,392,428; 459,815,893]` the first failure is
`447,392,428 + ⌈(805,306,361 − S)/6⌉`, where `S` is the maximal three-head root score over coprime
`P, Q` of degree `≤ 2^28−2`; a full split pencil gives `S = 805,306,362`. Over `ℂ` a split pencil
of that degree does not exist (§1b: odd part `134,217,727 ≫ 9`), so over `ℂ` the three-head
mechanism contributes nothing on this sub-window and the first failure is pushed to the
`μ_16`-cubic-pullback attack at the upper end `480,946,859`. Reading the Lean criterion (stated
for `char > 132`) in characteristic 0 therefore gives the complex answer `480,946,859`, pinned
modulo the complex optimality statement (A) for the counts between `459,815,894` and the attack.
This is the concrete instance the no-go map's S1 entry pointed to; the table extends the same
reasoning to the other twelve open cells.

## 5. What this gives the other lanes

- The **list lanes (01, 05, 10, 11)**: the complex list answer is conjectured at the upper
  endpoints; the single missing complex statement is the inverse theorem at gap `2/s*` (proved at
  `k+1` only). Proving it over `ℂ` is strictly easier than over `F_p` and would fix the whole `ℂ`
  column; the transfer statement (B) is then the separate `F_p` step.
- The **MCA lanes (07, 08)**: the complex MCA answer reduces to the cubic/few-head benefit bound
  over `ℂ` at production length, which at `n₀ = 64` is the single profile `(14,13,13)`
  (`cubic-benefit-char0.md`). That profile at production degree is the concrete target.
- The **transfer lanes (03, 09, 14-adjacent, 16)**: every row's `F_p` step is the same
  norm-non-vanishing / no-accidental-identity statement, which the transfer-wall verdict says is
  not characteristic-free. The Chai–Fan 2026/861 "Q1" (`Norm_{K_d/ℚ}(F_d(α)) ≠ 0`,
  `D = 83,860,066,393,667`; see `lit-digest-2026-12-17-window.md`) is a published instance of
  exactly this shape and should be cross-checked against the in-tree norm descent.
- The **contract (this lane)**: the sponsor's question is the `B ≈ 2^128` sponsor regime, not the
  benchmark primes; this table is for the benchmark cells. The same model rule applies to the
  sponsor-regime bracket (`SponsorRegimeBracketV4`): over `ℂ` the first failure sits at the
  bracket's upper ceilings (the reserved-fibre/anchor attacks, all characteristic-free), and the
  lower ends are the hidden-derivative machinery's reach, not a complex obstruction.

## 6. Reproduce

`python3 scripts/probes/s14_char0_answer_table.py --self-test` checks the `n=16` anchors
(list first-failures 6, 8, 11, 12 at budget 3; MCA 3 at every rate), that the model value lies in
each window, and the odd-part exclusions. `--table` prints the table above.
