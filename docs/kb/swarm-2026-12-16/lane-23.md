# Lane 23 — Collaborative decoding of interleaved Reed–Solomon codes against the MCA rank criterion

Branch: `claude/pp1216-l23-collaborative-decoding-mca`

## Why this lane exists

The repo's own no-go map (`docs/research/proximity-gap/surveys/2026-11-27-no-go-map.md`) closes
the energy / period route "as a route to the 13 integers" and ends with a short list of
directions it does recommend. One of them, S5, has never been worked:

> Read the interleaved-RS collaborative-decoding literature against the MCA rank criterion. The
> MCA rank test (a common solution space of folded-agreement equations whose dimension must drop
> for each scalar) is the same linear algebra as the failure condition of syndrome-based
> collaborative decoding. The one-line dismissal predates the era-3 rank formula.

Lane 17's novelty scout confirmed it is still open in the tree. The only in-tree contact is
`docs/research/proximity-gap/mca-projected-supports.md`, which cites Wachter-Zeh, Zeh and
Bossert for the dependence of syndrome rows.

## Tasks

1. **State both sides exactly.** Write down the in-tree MCA rank criterion (the era-3 rank
   formula and the modules that prove it; start from the no-go map, `DOSSIER.md` and
   `mca-projected-supports.md` on `origin/main`) and the failure condition of syndrome-based
   collaborative decoding for `m`-interleaved RS codes (Schmidt–Sidorenko–Bossert;
   Wachter-Zeh–Zeh–Bossert "increased decoding radius"; Puchinger–Rosenkilde power decoding;
   Bleichenbacher–Kiayias–Yung; Coppersmith–Sudan; Parvaresh; the failure-probability bounds of
   Schmidt et al. and later sharpenings). Give the dictionary: which matrix is which, what
   "decoding failure" means on the MCA side, what a bad scalar is on the decoding side.
2. **Transfer the failure counts.** The decoding literature bounds the number of error
   matrices on which the decoder fails, for random errors of a given weight. The MCA question is
   a worst-case count of scalars for a fixed pair of words. Determine exactly what the known
   failure bounds give for the MCA bad-scalar count: for two interleaved words (`m = 2`, a line)
   and for the folded / higher-interleaving versions the repo uses. State the radius reached and
   compare with the current brackets at rates 1/2, 1/4, 1/8, 1/16.
3. **Use the smooth domain.** The decoding bounds are for arbitrary evaluation points. On a
   2-power subgroup the syndrome matrices have extra structure (cyclic shifts, the folding map).
   Check whether that structure improves or destroys the rank bounds — exact computation for
   small `n` with `p` swept, against the in-tree exact MCA cells.
4. **Lean.** Formalise the dictionary as an equivalence between the two rank conditions against
   the in-tree definitions, and any transferred bound as a theorem with explicit parameters.
5. **Verdict.** Say whether S5 moves any bracket endpoint, is equivalent to something already in
   the tree (the June ledger's "reduces to GG25 curve-degree"), or is closed, and why.

## Honesty

A bound for random errors is not a worst-case bound; keep the two apart in every statement.
Label every claim Lean-proved, probe-backed or analysis only.
