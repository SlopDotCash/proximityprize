# A selected cofactor witness improves P2 quarter-rate safety

The [shared companion-degree proof](received-line-shared-quarter.md) now
reaches **531,840,292** safe errors under a stronger characteristic guard.
Both results apply to the second designated prime.

Lean proves MCA safety through **531,621,873 errors** on every injective
length-`2^30` grid, at dimension `2^28` and every positive interleaving width,
over finite fields of size at least `2^159` and characteristic greater than
**1,409,511,872,500**. The named second prime

$$
 P_2=2^{30}(2^{129}+13)+1
$$

satisfies both guards. At tolerance `2^-128`, the actual first failing MCA
count on every smooth P2 domain lies in

$$
 \boxed{[531621874,\;553648129]}.
$$

This raises the previous formal lower endpoint `531217288` by **404,586**.
The upper endpoint is the existing four-cubic witness. The stronger written
floor `536020001` remains **4,398,127** errors beyond the new formal floor.
The improvement concerns only the second-prime MCA lower bound at quarter rate.

## Removing the missing witness hypothesis

The earlier [cofactor contact theorem](received-line-witness-order.md) required
a section outside the cofactor. The new theorem constructs that section.
Work over any field K, with a surface `Q(X,Z,Y) != 0` and an irreducible
positive-Y-degree divisor F. Extract every repeated copy to write

$$
 Q=F^a H,\qquad a\ge1,\qquad F\nmid H.
$$

Let G be distinct scalar labels, with polynomial sections q_z satisfying
`F(X,z,q_z(X))=0`. If F and H have scalar/value total degrees at most m and s,
then the existing weighted resultant theorem shows that

$$
 |G|>b s+c m-bc,\qquad b=\deg_Y F,\quad c=\deg_Y H,
$$

forces some z in G with `H(X,z,q_z(X)) != 0`. This uses a nonzero resultant
in the original polynomial ring. Specialized leading coefficients may vanish.
No separability or simple-root condition is imposed. Taking H's bounds from
Q gives the convenient sufficient cutoff
`|G| > b*totalDegree(Q) + degY(Q)*m`.

In the MCA consumer, every factor exceeding the existing exceptional cutoff
already divides the companion surface. Its companion Y-degree bound supplies
the last inequality needed for this sufficient cutoff. Smaller assigned sets
are charged at the existing exceptional price.

For a finite injective coordinate grid and received pair `(u,v)`, write I_P
for the total actual received-line order of P. If every selected section has
degree at most d and at most e disagreements with `u+z*v`, the selected section
and the earlier contact theorem give

$$
 I_H\le\operatorname{wt}_d(H)+e\deg_YH.
$$

Weights, Y-degrees and received-line orders add under multiplication, including
coordinate/scalar content and repeated factors. Consequently, if
`wt_d(Q) <= W` and `R <= I_Q`, the new theorem proves

$$
 I_F\ge \left(\operatorname{wt}_d(F)+eb-
       \left\lfloor\frac{(W+e\deg_YQ-R)_+}{a}\right\rfloor\right)_+.
$$

The production consumer uses the weaker bound obtained by dropping division
by a. Thus multiplicity needs no square-free hypothesis, and its additional
saving is available for a future consumer. The parent defect has to be truncated at zero because 2,081 rows in this
numerical certificate have negative untruncated defect. The old scratch expression `R-(e+d)(l-b)` alone was not a
valid replacement in those rows.

## Full population and numerical certificate

For parent degree l and factor degree b, the polar chart receives

$$
 \Delta_{\rm new}=(W_Q+el-R_Q)_+ +(t-d)b,\qquad t=n-e.
$$

This is exactly the new contact inequality in the existing chart's convention.
The proof constructs the conditioned primary and companion, retains their
actual degrees and received-line orders, removes rich heads, selects cofactor
witnesses, applies the fixed-Hasse section theorem and allocates all remaining
labels. Every small-plane-degree case and failed jet guard keeps a proved
fallback. No geometric height or unproved component count is assumed.

The kernel checks all **8,246** nonzero parent/factor degree rows. Primary
order is 26 and companion order is 48. The binding row has six selected heads,
parent degree 45, factor degree 28 and companion plane degree 1422. Its full
bad-scalar cap is **2,147,483,620**, leaving **28** below the budget `2^31`.
Using the old contact input with these same choices costs **2,405,033,396**.
At one additional error, the binding branch still has valid interpolation
shapes but costs **2,147,483,652**, four above budget. Other branches need
increased scalar degrees. This tests the limit of these parameters. The true failure point remains open.

## Sources and validation

- [Cofactor selection and actual factor contacts](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorSelection.lean)
- [Unrestricted population consumer](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorPopulation.lean)
- [Production safety](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorQuarterSafety.lean)
- [Operational all-smooth bracket](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorQuarterAnswer.lean)
- [Exact algebra controls](../../../scripts/probes/probe_received_line_cofactor.py)
- [Independent numerical replay](../../../scripts/probes/probe_received_line_cofactor_quarter.py)
- [Choice certificate](../../../scripts/probes/received_line_cofactor_certificate.json)

The population proof adapts `ReceivedLinePopulation`; resultant selection uses
`SecondPrimeSectionResultant.divides_of_many_sections`, maximal extraction
uses Mathlib's `WfDvdMonoid.max_power_factor`, and cofactor pricing uses
`ReceivedLineWitnessOrder.scalar_witness_order`. The existing polar chart,
fixed-Hasse bounds and integer head-union bounds retain their original proofs.

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorSelection.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorPopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorQuarterSafety.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineCofactorQuarterAnswer.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineCofactorQuarterAnswer
python3 scripts/probes/probe_received_line_cofactor.py
python3 scripts/probes/probe_received_line_cofactor_quarter.py
```

All four modules print target axiom sets contained in `propext`,
`Classical.choice`, `Quot.sound`. The numerical table itself uses only
`propext`. Lean evaluates the bounds independently of the JSON choices.

The algebra probe checks 90 exact resultants, 54 avoiding-witness instances,
three strict-cutoff counterexamples, 162 maximal extractions, 918 local orders
computed by independent expansion and Hasse-coefficient methods, 112 strict
multiplicity savings and 22,500 integer budgets. It includes characteristic
two, repeated factors, coordinate/scalar content, and the literal P2 modulus.
Finite examples validate the implementation of the universal algebraic theorem.
The production statement follows from the Lean proof. The numerical replay independently
recomputes all degree rows, supporting slopes and interpolation counts with
exact integers and rationals.

Further gains need better factor allocation or sharper component estimates.
The stronger written quarter-rate proof also uses quotient/intersection,
moving-center and negative-curve arguments that this result does not formalize.
