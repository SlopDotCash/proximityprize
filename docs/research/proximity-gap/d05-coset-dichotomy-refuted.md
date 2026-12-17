# Target D05 (the coset dichotomy for the subspace-design minor on mu_n) is refuted

Lane 05 (regular-stage). Evidence classes **[C]** exact computation in this tree,
**[P]** written proof, **[H]** heuristic. This note refutes Target D05, the
"single most promising next step" proposed by the previous lane-05 run in
[`arc-folding-subgroup.md`](arc-folding-subgroup.md). The refutation is an exact,
end-to-end-verified computation, robust across a prime sweep to saturation.

## The target that is refuted

D05 (as stated in `arc-folding-subgroup.md`) proposed a dichotomy for an
over-budget closed-ball list on `mu_n`. Writing `F` for a nonzero `F_p`-linear
combination of the order-`r` minors of the Yuan-Zhu subspace-design matrix
(arXiv:2612.20746), `deg F = D`:

> **D05 [open, proposed].** Either
>   (i) `sum_i min{r, ord_{g^i} F} <= C * D * log_p n` (a poly-log, not `n`, loss,
>       enough to feed the Yuan-Zhu list count and give list size `n^{O(1)}`), **or**
>   (ii) the agreement sets of the list are unions of cosets of a subgroup `mu_D`
>        (`D | n`), *equivalently the beta-numbers of its GM-MDS shape collide mod
>        `n` (nonempty `n`-core)*, in which case the list is counted by the
>        Section-4 quotient formulas and bounded by the ceiling.

D05 was the subspace-design-minor form of the lane brief's seed (a): an
over-budget list either makes a reduced intersection matrix singular along a
coset-type pattern, or it does not exist.

## The construction: explicit over-budget lists on mu_n

The refutation uses the in-tree over-budget list construction of
[`list-volume-obstruction.md`](list-volume-obstruction.md) Section 1, instantiated
exactly on `mu_n`. A received word is a monic polynomial `Q` of degree `t = k+1`.
Its radius-`(n-t)` list is
```
  { Q - Z_S : S a (k+1)-subset of mu_n,  Z_S(X) = prod_{x in S}(X-x)  matches Q
              in degree k }  =  all RS codewords (deg < k) agreeing with Q on
              exactly the (k+1)-set S.
```
`Q - Z_S` has degree `< k` iff `Z_S` and `Q` share the degree-`k` coefficient,
i.e. iff the first elementary symmetric function `e_1 = sum(S)` is fixed. So a
closed-ball list at agreement `t = k+1` is exactly a set of `(k+1)`-subsets of
`mu_n` sharing `e_1`; Section 1 shows the largest such class has size
`>= C(n,t) p^{-r} >= 2^{n/32}` at the sponsor gap `r ~ n/(32 log p)` — over
budget and super-polynomial. The construction works on every injective domain,
`mu_n` included; it was **not** previously checked whether, on `mu_n`, its
agreement sets carry coset structure.

Probe: [`scripts/probes/regular_stage/d05_coset_dichotomy.py`](../../../scripts/probes/regular_stage/d05_coset_dichotomy.py)
(`--cases`, PASS, exit 0). Every reported list is verified end to end: the actual
received word `Q` and codewords `Q - Z_S` are built and their agreement sets are
checked to equal `S` exactly, the codewords are checked distinct and of degree
`< k`, and each agreement set is tested for coset-union structure.

## R1 — D05(ii) is false, robustly to saturation in `p`

At `n = 16`, `k = 8`, agreement `t = k+1 = 9` (**beyond** the Johnson radius
`sqrt(n(k-1)) = 10.583`), full enumeration of all `(k+1)`-subsets finds the
largest closed-ball list and tests the coset structure of its agreement sets.
Sweeping `p` from `97` up to `61441` — spanning large odd part (`p-1 = 2^5*3`,
`2^5*21`, `2^4*75`, `2^5*81`, `2^5*161`) and large 2-part (`2^12*3`, `2^12*15`):

| `p`    | odd part | list size `L` | non-coset agreement sets | ball-verified |
|--------|----------|---------------|--------------------------|---------------|
| 97     | 3        | 144           | 144 / 144                | yes |
| 673    | 21       | 39            | 39 / 39                  | yes |
| 1201   | 75       | 36            | 36 / 36                  | yes |
| 2593   | 81       | 36            | 36 / 36                  | yes |
| 5153   | 161      | 35            | 35 / 35                  | yes |
| 12289  | 3        | 35            | 35 / 35                  | yes |
| 61441  | 15       | 35            | 35 / 35                  | yes |

The list size descends from `144` (small field, extra additive coincidences) and
**stabilises at `35` in the saturation regime** (`L = 35 >> n = 16`), with **every**
agreement set non-coset at every prime, and the winning class has `e_1 != 0` (it is
not the antipodal/`mu_2`-coset class). So an over-budget, beyond-Johnson list on
`mu_n` does **not** have coset-structured agreement sets. D05(ii), as literally
stated, is false. This is not a small-field artifact: it persists unchanged to
`p = 61441` and is stable in `p`. **[C]**

## R2 — the "equivalently" in D05(ii) is false

D05(ii) identified "agreement sets are coset unions" with "the beta-numbers of the
GM-MDS shape collide mod `n` (nonempty `n`-core)". These are **not** equivalent.
The GM-MDS shape invariant of a list of `L` codewords of message degree `k-1` is
the interior rectangle `(k-1)^L`, whose abacus `n`-core is nonempty **iff** `n`
does not divide `k-1` (in-tree `RectNCore.rectBeta_nCoreEmpty_iff`, axiom-clean).
For `0 < k-1 < n` the `n`-core is always nonempty — so the `n`-core / HOMDS
certificate is degenerate for *every* list, including the R1 lists whose agreement
sets are non-coset. "Nonempty `n`-core" therefore does **not** imply coset
agreement sets: the shape-level certificate cannot see the coset structure of the
agreement sets. The two sides of D05(ii)'s "equivalently" diverge exactly here.
This is the in-tree **core-vs-list split** made concrete
(`NCoreEmptyCParametrization.lean`: the `n`-core / support count does not control
the `F_p` codeword list). **[C] (R1) + [L] (R2 rectangle fact).**

## R3 — scale disconnect, and D05(i) fails too

The over-budget lists have `L >> n` codewords, verified exactly at `n = 32`
(`p = 6113`, odd part `191`: `L = 574` sampled, all non-coset, ball-verified) and
`n = 64` (`p = 6977`, odd part `109`: `L = 504` sampled, all non-coset,
ball-verified), with `L` a lower bound on the true maximum (any equal-`e_1` set is
a genuine common ball). A GM-MDS / `n`-core "shape" is an `n x n` object encoding
at most `n` codewords; a list of more than `n` codewords has no single-shape
`n`-core description at all, so no single-shape `n`-core statement can bound it.
And since these lists are super-polynomial (Section 1: `>= 2^{n/32}`), D05(i) —
whose whole purpose was to feed Yuan-Zhu to a list bound `n^{O(1)}` — cannot hold
for them: a poly-log root bound would force a polynomial list. Both horns of D05
fail. (Independently, the equidistribution step Yuan-Zhu needs is already vacuous
on `mu_n` — [`arc-folding-subgroup.md`](arc-folding-subgroup.md) — so D05(i) has no
machinery to feed in the first place.) **[P] + [C].**

## Why D05 was ill-posed, and what survives

D05 tried to control an over-budget list through a *single* algebraic shape (the
GM-MDS / `n`-core certificate) and a coset/no-coset alternative. The genuinely
over-budget lists on `mu_n` are (i) super-linear in count (`L >> n`), so no
single `n x n` shape describes them, and (ii) carry **non-coset** agreement sets.
The coset-structured, `n`-core-governed configurations (dyadic `Z_U(X) G(X^D)`,
Section 4) are a *different*, smaller family — the ones the quotient formulas and
the tower already handle. The `n`-core / HOMDS obstruction (H1, H2) is exact and
correct, but it lives at the scale of `<= n` distinguished codewords and counts
*supports*, not the `F_p` codeword list; it does not reach the over-budget regime.

What survives is the in-tree reading already recorded in
`NCoreEmptyCParametrization.lean` and the no-go map (C24, H4): the regular-stage
list question is **not** a coset dichotomy on a subspace-design minor, but the
open bound on the `F_p` codeword list `L` itself (`SubJohnsonListBound`), which the
`n`-core enumeration does not control. The lane brief's seed (a) in its D05 form is
closed as refuted.

## Status

- **Refuted [C]:** Target D05(ii), literally — over-budget beyond-Johnson lists on
  `mu_n` have non-coset agreement sets, robustly to `p = 61441` (R1), and the two
  formulations of D05(ii) are inequivalent (R2).
- **Refuted [P/C]:** Target D05(i) for these lists, hence the whole dichotomy — the
  lists are `L >> n` and super-polynomial, beyond any single `n`-core shape and
  incompatible with a poly-log root bound (R3).
- **Unchanged:** the exact `n`-core theorems H1 (`HOMDSSmoothObstruction`) and the
  rectangle dichotomy (`RectNCore`); the arc-folding/subspace-design obstruction;
  the core-vs-list split. None of these is a list bound, and none is touched.
- **Open (unchanged):** `SubJohnsonListBound`'s `L` — the `F_p` codeword-list
  growth — is the real regular-stage quantity and remains open.

Reproduce: `python3 -I scripts/probes/regular_stage/d05_coset_dichotomy.py --cases`
(PASS, exit 0; runs in about 35 s).
