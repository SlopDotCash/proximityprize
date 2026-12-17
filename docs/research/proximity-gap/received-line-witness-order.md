# A cofactor contact budget from one section outside it

For any field, let `P(X,Y)` be a polynomial and let `q(X)` be a polynomial
with `P(X,q(X)) != 0`. On any finite injective coordinate grid, prescribe
ordinates `y_x`, and let `e` bound the number of disagreements `q(x) != y_x`.
The new Lean theorem proves

$$
 \sum_x \operatorname{ord}_{(X-x,Y-y_x)}P
 \le \deg_X P(X,q(X))+e\deg_Y P
 \le \operatorname{wt}_d(P)+e\deg_Y P
$$

when `deg q <= d`. Repeated factors, coordinate content, zero coordinate
fibers and small characteristic are allowed. The nonzero restriction is
essential. The off-site degree charge is sharp, already for `P=Y^b, q=1`
at the received point `(0,0)`.

The proof uses the ordinate Taylor expansion. At an agreement, every term
retains the full mixed order. At a disagreement, every coefficient retains
at least the mixed order minus the value degree. Coprime coordinate factors
then sum these restrictions against the degree of the single nonzero
polynomial `P(X,q(X))`.

[ReceivedLineWitnessOrder.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineWitnessOrder.lean)
also proves `scalar_witness_order`: specializing the scalar can only increase
mixed order, provided the specialized polynomial is nonzero. Thus the bound
controls original received-line orders after choosing an actual scalar
section. Its polynomial axes are explicit: apply it to
`F.map Bivariate.swap.toRingHom` for the surface convention of
`ReceivedLineHeightDiscount.receivedOrder`.

The theorem `repeated_factor_budget` checks the separate natural-number
accounting. If `Q=F^a H`, `a>=1`, the total orders satisfy
`R <= a I_F + I_H`, `I_H <= W_H+e c`, the weights satisfy
`a W_F+W_H <= W`, the degrees satisfy `a b+c=l`, and `R<=W+e l`, then

$$
 I_F\ge W_F+eb-(W+el-R),
$$

with subtraction truncated at zero. This lemma checks the arithmetic;
it does not construct a factorization or a section outside `H`.

## Remaining integration and exact scope

The contact theorem alone leaves the first-failure bracket at
**[531217288, 553648129]**. The subsequent
[cofactor selection and population proof](received-line-cofactor-quarter.md)
removes all repeated copies of a selected factor and uses a nonzero resultant
to find a section outside the cofactor. It raises the Lean first-failure floor
to **531621874**. The [written variance proof](mca-quarter-variance.md)
reaches **536020001** using additional quotient, intersection and moving-center
estimates.

The original motivation was to replace the old mass input
`R_Q-n(l-b)` by `R_Q-(e+d)(l-b)` using the cap `W_F <= W_Q-d(l-b)`.
That substitution needs a sign check on the parent defect. The population
proof truncates the defect at zero before subtracting it, which also covers
the 2,081 rows where the raw defect would be negative.

## Validation

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineWitnessOrder.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineWitnessOrder
python3 scripts/probes/probe_received_line_witness.py
```

All seven printed Lean theorem dependencies are confined to `propext`,
`Classical.choice`, and `Quot.sound`. The exact probe tests restriction orders,
scalar specialization, repeated factors, coordinate content, the off-site sharp
case, the excluded zero-restriction case, and repeated-factor integer budgets.
Finite-field examples are controls for the universal proof, not production
cutoff evidence. The probe reduces the zero-restriction examples modulo the
field characteristic; testing their integer representatives for literal zero
would be incorrect.
