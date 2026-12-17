# Swarm lane 10: half-rate list floor (2026-12-16)

Running log of the half-list-floor lane. Evidence labels: [L] kernel-checked
Lean, [P] written proof, [C] exact computation, [H] heuristic.

## State at start

- Kernel-checked half-rate list floor in the sponsor regime: 344,324,637.
  Written floor: 351,391,825 ([68 cases](combined-722350.md)). Ceiling: 524,288,001.
- The [dimension obstruction](secant-rank.md) is a necessary condition on
  over-budget lists. Its Lean file `SecantBudget` took three inputs:
  `labels`, `planes`, `tensors`.

## Results

1. [L] **The label inequality is a theorem.**
   `SharedLabelBound.list_card_le_choose` proves $M\le\binom{r+s}{r}$ for every
   Reed–Solomon list: any field, any injective grid, any $k$, any marking with
   at least $k$ hits per message. Here $r,s$ bound the affine dimensions of the
   messages and of the locators of the unmarked sites. The abstract statement
   `card_le_choose` needs only two families of vectors with disjoint supports
   on each label and intersecting supports across labels. This discharges the
   `labels` input of `SecantBudget.Inputs` for scalar lists.
   `bls_dimension` gives combined dimension at least 131 above the BLS budget
   with no hypothesis. The inputs `planes` and `tensors` (needed for 132 and
   133) remain written.

## Dead ends and observations

- Restricting sites at random and reapplying the label inequality is circular:
  the surviving dimension is about $(n/g)\ln M$ and the bound returns $M$.
- The one-sided shift inequality (3) of the shared-label note with the trivial
  bound $S_w\le n-A+w+1$ gives
  $M\binom{A-k+r}{r}\le\binom{n-k+r}{r}$ [P]. The same bound follows by double
  counting over sites and induction on $r$. At 549,453,955 agreements it
  forces $r\ge24$ above the BLS budget, which
  [weighted plane incidences](weighted-plane-lists.md) already cover. It does
  not limit lists of large dimension.

## Live

(see the end of this file)
