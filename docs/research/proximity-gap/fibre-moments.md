# Marked full fibres inside the quadratic moment test

The [exact verifier](../../../scripts/probes/fourth_order_lists/fibre_moments.py)
closes the three retained moment patterns that blocked the previous
low-weight descent at **722,298,000 agreements**. Their new schedules
use 6, 29 and 9 sections. This note proves the additional local/global
comparison; it does not by itself assemble a list endpoint.

## A marked incidence budget

Use the coefficient factorization and Newton data of
[signed-7225.md](signed-7225.md#groupwise-charges). For a primitive
squarefree factor group

`F_i(X,Y)=sum_{j=0}^{t_i} A_j(X)Y^j`,

its weighted height is `t_i D+E_i`, with `E_i>=0`, and its
multiplicity is `lambda_i`. At site a, let `I_i(a)` indicate that
its specialization is a full fibre at the received value y_a.
Then the leading coefficient is nonzero and
`A_{t_i-1}(a)=-t_i A_{t_i}(a)y_a`.
For a degree-at-most-D trajectory f, the polynomial

`t_i A_{t_i} f + A_{t_i-1}`

has degree at most `D+E_i`. It is identically zero for at most one
trajectory, the rational group mean (when that rational function is
actually an eligible polynomial). Remove that trajectory. Every marked
full fibre is now a distinct root of this nonzero polynomial, so

`sum_{a in I_f} I_i(a) <= D+E_i`.                         (1)

For every convex combination x_a of the remaining marked-hit indicators,
including the minimum-norm point used in adaptive interpolation,

`sum_a x_a I_i(a) <= D+E_i`.                            (2)

There is no `n-A` term in (2): the charge is on marked full fibres.
The earlier signed test used an unweighted count over all sites, which
needs that term. Removing at most one mean per group is essential;
it is included in the existing `2d` exception allowance, together with
coefficient roots.

## Quadratic local certificate

Let C_ij be the existing discriminant/resultant Newton charges, h the
content order, and g the local contact loss. Choose integer prices
`c0,Q,z_ij,u_i>=0`, an integer s of either sign, and `M=10^9`, such that

`u_i + 2(t_i-1) z_ii + sum_{j<i} t_j z_ji + sum_{j>i} t_j z_ij <= M lambda_i`.

This is exactly the height-column convention of the preceding signed
proof. For every retained Newton state require,
for all real `0<=x<=1`,

`Q x^2 + (s-Mg+sum_i u_i I_i)x + c0+Mh+sum_{i<=j} z_ij C_ij >= 0`. (3)

The verifier checks both endpoints and the interior minimum of this
quadratic by integer comparisons. Its states keep the full-fibre bits;
it does not reuse a compression that forgets them. At fixed Newton-loss
runs, only the first content order is needed: advancing content adds
`M(1-x)>=0` to (3).

Sum (3) over sites, apply (2), and use the existing pair budgets and
height absorption. For retained degree `d0=r+sum_i lambda_i t_i`, the
mean deficit is at least `B-(Q/M)nV`, where

```
B = (d0-1)D + A - 6
    - [n c0 + A s + Q A^2/n
       + D sum_{i<=j} z_ij t_i(t_j-[i=j]) + D sum_i u_i]/M.
```

The constant `-6` is valid for both weights nine and ten; the
weight-nine branch is weakened by one. The surplus coefficient heights
cancel because `sum h+sum lambda_i E_i <= (d-d0)D+e` and the
price-column bounds above hold. This is the existing quadratic-moment
argument with a new marked-incidence charge. No independence assumption
between hit indicators and fibre events is used.

## Exact certificates

Use `n=2^30`, `D=2^29-1`, `A=722298000`, the same prime-field,
injective-grid and packed joint-hit setting as the preceding half-rate
list proof, and source
`(320000,237343,429370,44154,1502283)`.
The 64-interval curvature construction is explained in
[the curvature argument](fibre-low-weight.md#source-curvature).

| d0 | r | retained partition | full-state count | sections |
|---:|---:|---|---:|---:|
| 22 | 8 | `1^8 2^3` | 3,581 | 6 |
| 23 | 6 | `1^11 2^3` | 7,849 | 29 |
| 24 | 4 | `4^5` | 43 | 9 |

All integer prices are embedded in `CERTIFICATES` in the verifier.
The last pattern uses no full-fibre price; its improved ordinary moment
row is included to make the three fallback certificates self-contained.
There are 11,473 full-state checks. The source, quotient masses,
local polynomial inequalities, schedule overlaps and strict surplus
comparisons are all recomputed exactly.

```
python3 -B -m scripts.probes.fourth_order_lists.fibre_moments --report /tmp/fibre-moments-final.json
```

The verifier also checks 3,720 exact convex-averaging controls. A separate
small-field algebra control demonstrates both sharpness and the necessity
of excluding the mean: over F_97 on the six sixth roots, `Y^3+X^6-1`
has all six full fibres at mean zero, whereas the non-mean polynomial
`X^2-1` meets exactly D=2 of them. These are controls of the elementary
lemma, not small-field evidence for a production threshold.

The local Newton and rank theorems and proper-section geometry remain
written inputs. This comparison concerns joint list trajectories only.
There is no implication to the nonjoint MCA threshold, and no assertion
of a whole-list endpoint from these three patterns.
