# A received-line height bound raises quarter-rate safety on the second prime

At length $n=2^{30}$ and tolerance $2^{-128}$, Lean proves MCA safety
through **531,217,287 errors** on every injective evaluation domain over
the second benchmark prime $p_2=2^{30}(2^{129}+13)+1$, at every positive
interleaving width. The code has dimension $2^{28}$. On smooth domains
the [first failing integer](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineQuarterAnswer.lean)
lies in **[531,217,288, 553,648,129]**. The four-cubic construction gives
the upper end of this interval.

| Lean proof | Safe through | Gain in errors |
|---|---:|---:|
| [Quadratic Hasse estimate](quadratic-hasse-quarter-safety.md) | 530,085,876 | — |
| [Integer union estimate](integer-quadratic-quarter-safety.md) | 530,118,620 | 32,744 |
| Received-line height estimate | **531,217,287** | **1,098,667** |

The combined gain is **1,131,411**. The [written variance argument](mca-quarter-variance.md)
still goes **4,802,713 errors** further. Both comparisons concern the
second prime. The new safety theorem also holds over every finite field
of size at least $2^{159}$ and characteristic greater than
**1,197,894,177,604**. The stronger high-budget bounds for the BLS
scalar field use different parameters.

## How the contact estimate reaches the decoding bound

Set $d=2^{28}-1$. At site $x$, write $i_x(F)$ for the local order of
a polynomial $F$ at $X=x$, $Y=u(x)+Zv(x)$, with $Z$ treated as a
coefficient variable. The primary interpolant $Q$ has actual degree
$l$ in $Y$, weight at most $W_Q$ for weights $(1,d)$ in $(X,Y)$,
and total order at least $R_Q$. For a nonzero factor $F$ of value degree
$b$ and weight $w$, [additivity of the defect](received-line-height-discount.md)
gives

$$
 \sum_x i_x(F) \ge (n-d)b+w-\Delta, \qquad
 \Delta=\max(0,(n-d)l+W_Q-R_Q).
$$

Writing $Q=FH$ also gives $w\le W_Q-(l-b)d$. All further copies of $F$
stay in $H$. The proof includes coordinate content and scalar content,
so neither interpolant needs to be square-free. The distinct irreducible
factors covering the chosen sections have total value degree at most $l$.

The mixed Hasse conditions now retain
$i_x(Q)\ge r-\mathrm{drop}\cdot\mathrm{own}(x)$, where $\mathrm{own}(x)$
counts the chosen cores containing $x$. Each of the $p$ cores has been
cropped to $c$ sites. Summing gives $R_Q=rn-\mathrm{drop}\cdot pc$.

For the weighted change of variables $X=h+1/T$, $Y=Y'/T^d$, the
[chart lemma](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineChartOrder.lean)
proves

$$
 i_{(x,y)}(F) \le
 i_{((x-h)^{-1},(x-h)^{-d}y)}(\operatorname{chart} F) \qquad (x\ne h).
$$

Taylor translation and reflection transport the powers of the coordinate
roots. An injective fraction-field map extends the argument to the scalar
polynomial coefficient ring. The polar sections use the same center $h$,
chosen outside the grid. This order comparison works in every
characteristic. The discriminant and polar estimates require the
characteristic bound above.

Let $W$ be the proved weight cap for a factor, and $m$ its total degree
cap in $Z,Y$. For $0\le a<b$ define $s_+=\max(s,0)$ and put

$$
 \begin{aligned}
 A&=((2b-2)W-b(b-1)d)_+, &G&=((2b-2)m-b(b-1))_+,\\
 R&=((n-d)b+W-\Delta)_+, &E&=(2aR-n(a(a+1)+1))_+.
 \end{aligned}
$$

The [factor height theorem](received-line-factor-height.md) bounds the
degrees of the reduced tangent denominators $H_z$ over the retained
sections in this chart by

$$
 \sum_z \deg H_z \le 2(A-E)_+G+2Wm.
$$

The replacement of $w$ by $W$ uses monotonicity of the entire remaining
height. Substituting into the contact lower bound alone would be invalid.
The supporting inequality includes orders above $b$ and requires $a<b$.

The [section bound](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineSectionCap.lean)
inserts this estimate in the fixed Hasse argument and retains the earlier
bounds for every failed jet condition or low degree.
[Population accounting](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLinePopulation.lean)
then constructs the interpolation surfaces and assigns the bad scalars.
The choices of jets may depend on both $l$ and $b$.

## Exact production certificate

The head threshold is 2,075,068 and the cropped core size is 542,524,282.
Here are the largest charges over all degree allocations.

| Chosen cores | Maximum bad-scalar charge | Binding actual parent/factor degrees |
|---:|---:|---:|
| 0 | 831,058,309 | 47 / 32 |
| 1 | 1,257,495,315 | 46 / 31 |
| 2 | 1,692,510,927 | 45 / 31 |
| 3 | 2,117,986,612 | 44 / 30 |
| 4 | 2,035,109,396 | 43 / 29 |
| 5 | 2,132,840,341 | 42 / 28 |
| 6 | **2,147,374,531** | 41 / 28 |

The maximum leaves **109,117** slots below $2^{31}$. The independent
integer replay checks all **6,944** nonzero allocation rows, both direct
and closed interpolation counts, and all field/jet/cut guards. It also
checks 28,826 saturated-order inequalities. Removing the height discount
raises this certificate's bound to 3,316,842,776. Replacing the actual parent
degree by its allowed maximum gives 2,519,018,971. Both changes exceed budget.

At 531,217,288 errors, the degree-1200 companion in the binding branch fails
its strict interpolation count. Degree 1201 repairs that count, but the
repaired recipe gives 2,147,692,799. This computed boundary is a limitation
of these parameters. MCA failure and optimality both remain open at that step.

A separate exact polynomial probe checks 3,276 chart transports in
characteristics 2, 3, 5, and 7, including repeated factors, inseparable
fibers, coordinate/scalar content, zero contact, $d=0$, and extra weight
clearing. Four counterexamples demonstrate why the chart center must be
excluded. The Lean transport theorem handles arbitrary fields.

## What remains to reach the written bound

The [written floor of 536,020,001](mca-quarter-variance.md) uses graph
intersection, ramification, factor-quotient and moving-center estimates.
The new logarithmic height bound proves a weaker estimate.

There is an exact comparison at an earlier written parameter set in
[the multiplicity argument](core-multiplicity-mca.md):
`b=105, W=28857118954, m=7750, e=534425000`, with primary order 55
and three cropped cores. The old logarithmic height cap is
9,834,170,407,245,664,120; the newly proved discount lowers it to
**181,932,880,251,553,240**. The written graph estimate used there is
**36,908,989,565,119,250**, still strictly smaller. A sharper bound on the
actual heights could be true; this comparison only shows why the new
logarithmic estimate does not replace that geometric argument.

## A further shared-budget theorem

`ReceivedLineJointBudget.joint_budget` proves that the same set of distinct
common irreducible factors simultaneously shares the primary value degree,
companion total degree, primary weight, and primary received-line defect.
Both parents may contain arbitrary repeated factors and content. The proof
uses induction on the finite factor product and nonnegative defect for every
omitted copy. This enables joint allocation of contact and intersection
resources; the present numerical theorem only uses the actual primary
degree and individual factor defect caps. No extra cutoff is claimed from
this additional theorem alone.

A [cofactor estimate](received-line-witness-order.md) can exploit a section
outside the complementary factor. The [selection proof](received-line-cofactor-quarter.md)
now constructs this section and raises the Lean safety endpoint to **531,621,873**.

## Reproduction

The final declarations are in
[ReceivedLineQuarterSafety.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineQuarterSafety.lean)
and [ReceivedLineQuarterAnswer.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineQuarterAnswer.lean).
All new modules print their target axioms; only `propext`, `Classical.choice`
and `Quot.sound` are used. The numerical table is kernel evaluated.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineQuarterSafety.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineQuarterAnswer.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineQuarterAnswer ArkLib.Research.ProximityGap.Frontier.ReceivedLineJointBudget
python3 scripts/probes/probe_received_line_quarter.py
python3 scripts/probes/probe_received_line_chart.py
```

The [choice table](../../../scripts/probes/received_line_quarter_certificate.json)
is input to the independent Python replay. The Lean kernel evaluates its
own numerical certificate without reading this file.
