# Keeping both budgets through a singular resultant

The new [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/JointJetResultantDegree.lean)
proves a sharper bound for the actual lower equation used by
`PinnedResultantList`. It leaves that counting theorem unchanged.
There is **no new list or MCA cutoff** in this result.

Let the eliminated highest jet be `Y_d`, with actual degree `m > 0`.
Give jet `Y_i` arbitrary natural weight `w_i`, give `X` weight zero,
and suppose the input has weighted degree at most `J`. Then

$$
 \deg_w\operatorname{Res}_{Y_d}(Q,Q_{Y_d})
 \le (2m-1)J-m^2w_d.
$$

This is a degree theorem over every commutative ring. No separability or
characteristic hypothesis is needed. A nonzero coefficient at exponent
`j` retains the budget `deg_w(a_j)+j w_d <= J`; differentiation changes
that budget to `J-w_d`. The Sylvester determinant contains `m-1` input
coefficients and `m` derivative coefficients. Its row shifts remove
another `m(m-1)w_d`. Thus the entire deduction is `m²w_d`.
This extends the existing total-degree subtraction in `JetResultantDegree`;
the new information is its simultaneous propagation in derivative index.

For total jet degree at most `V`, derivative index at most `W`, and a
compatible cap `m <= c <= V`, `dc <= W`, the checked consequences are

$$
 V'=(2c-1)V-c^2,\qquad W'=(2c-1)W-dc^2.
$$

In particular `V' < 2cV` when `c,V > 0`. The derivative index supplies
the next cap `floor(W'/(d-1))` when `d > 1`. The theorem
`lower_joint_min` automatically replaces a supplied cap by
`min(c,V,floor(W/d))`, avoiding an incompatible-cap hypothesis.
For affine weights `w_i=u+bi`, `lower_affine_joint` gives

$$
 \deg_w\operatorname{Res}(Q,Q_{Y_d})
 \le (2c-1)(uV+bW)-c^2(u+bd).
$$

Both `u` and `b` may be zero. Strict comparison with `2c(uV+bW)`
requires a positive combined budget.

## Guards and reuse

`singular_lower_joint` proves that the lower equation is nonzero and
vanishes on every polynomial solution where the highest separant
vanishes. It assumes a field, irreducibility of `Q`, and the explicit
nonzero cast `(m : F) != 0`. Characteristic zero or characteristic
greater than the cap suffices. These assumptions are not imposed on
the degree-only theorems.

An inactive highest jet must instead be removed by taking coefficient
zero. `inactive_coefficient` proves nonvanishing, preservation of every
weight budget, and equality of differential specializations. The empty
padded Sylvester determinant is one and would lose those solutions.
For active factors the envelope is superadditive in `(m,J)`;
`envelope_superadd` proves the arithmetic inequality, while
`envelope_inactive` pays for an additional inactive factor. These are
aggregation lemmas, not a replacement formal list-counting assembly.

## Sharpness and exact controls

The degree bound cannot be reduced using these caps alone, even for
irreducible equations in characteristic zero. For `d >= 2` and
`V >= W >= dm`, set

$$
 a=1+Y_0^{V-W+(d-1)m}Y_1^{W-dm},\quad
 b=1+Y_0^{V-W}Y_1^W,\quad Q=aY_d^m+Xb.
$$

The exponent vectors of the two nonconstant monomials have determinant
`m(dV-W) > 0`. Hence `a,b` have no common factor: on the algebraic torus
their common zero set is finite, and neither has a coordinate factor.
The polynomial is primitive and Eisenstein at `X` over
`Q(Y_0,Y_1)[X]`, so it is irreducible. Its resultant is
`m^m a^m (Xb)^(m-1)`. Its total degree and derivative index attain both
bounds simultaneously, as does every nonnegative affine combination.
This sharpness argument is written; the universal upper bounds are in Lean.

The [exact probe](../../../scripts/probes/probe_joint_jet_resultant_degree.py)
checks the resultant identity and coefficient gcd on 48 such families,
48 mixed-support equations, 3,424 envelope cases, and six guard controls.
It covers characteristic-two inseparability, repeated factors, weight
zero, an incompatible cap, inactive jets, and unbounded value degree at
index zero. The inactive check explicitly distinguishes Sympy's zero
polynomial convention from the padded determinant used in Lean.

## Production impact

At the four published pinned profiles, retaining both caps gives:

| Rate | Old first degree cap `2cV` | New `V'` | New `W'` | Next top cap |
|---|---:|---:|---:|---:|
| 1/2 | 56,704 | 52,165 | 12,350 | 6,175 |
| 1/4 | 89,544 | 82,274 | 20,252 | 10,126 |
| 1/8 | 126,712 | 117,202 | 26,600 | 13,300 |
| 1/16 | 178,476 | 166,193 | 34,026 | 17,013 |

Replaying the three elimination stages with these envelopes lowers the
old pinned price by less than **four parts per million** on every row.
The regular order-three term dominates. Holding each support fixed,
the price-only minimum agreement count drops by 160, 242, 241 and 235.
Those numbers are **not radius gains**: the published sufficient interpolation-surplus test already
fails at one fewer agreement than its published boundary. This is failure
of that certificate, not nonexistence of an interpolating equation. Even granting
zero cost for every singular branch leaves all four source boundaries
unchanged under that test. The probe verifies these comparisons with integer and rational
arithmetic, including both neighbors of every price-only crossing. It
reuses the published, checked rank and source-count metadata; it does not
recompute the interpolation matrices.

The replacement recurrence is a numerical estimate supported by the
elimination lemmas and envelope arithmetic; it is not integrated into
`PinnedResultantList`. No weighted regular-price or geometric pullback
proof is duplicated. The historical profiles here serve as controls. For the strongest
applicable bounds, see the [threshold review](full-prize-review.md).

## Checks

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.JetResultantDegree
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/JointJetResultantDegree.lean
python3 scripts/probes/probe_joint_jet_resultant_degree.py
```

All sixteen new public theorems print their axioms. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Eight additional temporary Lean
clients check inactive and zero-budget cases, an incompatible cap, the
linear envelope, and all four first-stage numerical budgets.
