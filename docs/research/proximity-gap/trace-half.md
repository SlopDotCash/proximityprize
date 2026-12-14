# Recovering a rational centre from the weight-eight coefficient

For $n=2^{30}$, $k=2^{29}$, any injective grid over a prime field
$p\ge P_{\rm BLS}$ and all positive interleaving widths, at most
$\lfloor p/2^{128}\rfloor$ messages can have **723,236,450 agreements**
with one fixed centre, counting messages with more agreements as well.
Thus **350,505,374 errors are safe** and first list failure is at least
**350,505,375**. This gains 459 errors over
[averaged punctures](shift-half.md), including its adjacent decision.
It is a written proof with an [exact arithmetic replay](../../../scripts/probes/fourth_order_lists/trace_half.py).
The exact crossing remains open.

The [trace root count](../../../ArkLib/Research/ProximityGap/Frontier/TraceCentre.lean),
[weighted test](../../../ArkLib/Research/ProximityGap/Frontier/TraceContact.lean)
and [multiplicity version](../../../ArkLib/Research/ProximityGap/Frontier/TraceMultiplicity.lean)
have Lean proofs. The last gives the strict second moment directly from
the contact bound in terms of the specialized root multiplicity, the
height bound and a marked non-trace word. The interpolation and remaining
population estimates are separate written inputs at both schedules.
See [two further stops](trace-stopped-half.md) for the improved threshold.

[The primitive coefficient proof](../../../ArkLib/Research/ProximityGap/Frontier/TracePrimitive.lean)
derives the contact and content bounds from the product decomposition
and local length inequality for the translated coefficient. The
[stopped comparison](trace-stopped-half.md) is an independent schedule.
For the current strongest intervals see [the list record](grand-list-experiments.md).

## Trace test for the five partitions

Retain the notation of [the stopped argument](stopped-half.md#the-retained-linear-factor-of-weight-eight)
and [the hit moment proof](linear-hit-moment.md#removing-degree-one-groups).
Set $A=723236450$, $D=k-1$, $\gamma=A-D+4$, gap $U=4200000$,
and target second moment $M=453960/10^6$. Take the degree-sixteen
last-linear factor of weight eight, with excess $e=\Delta+8-16D$.
For a shortest weight-eight monomial of length $r$, let $m$ be
the remaining ordinate degree in its coefficient after removing
the degree-one groups, including multiplicities in $m$. The lower
grade $\max(48,3m+5r)$ equals 57 only for $r=6,m=9$,
since $3\le r\le8$ and $m+r\le16$. There are five such partitions
in the verifier. We treat all five for
$$
                       e\le E_*=536000000 .
$$

Let $P(X,Y)$ be the product of the remaining primitive groups with
their multiplicities, of ordinate degree nine. Write $P_i(X)$ for
its coefficients. As in the hit moment argument discard polynomial
roots of the original coefficient (at most ten here). Also discard
the single polynomial
$$
                       -P_8/(9P_9)
$$
if it belongs to the list. The combined charge is at most eleven,
within the original reserve of thirteen. The trace is taken over the
algebraic closure and $9$ is invertible.

Suppose there is a distribution on the remaining tight words with
marked probabilities $p_a$ satisfying $\sum p_a^2\le Mn$.
Write $h_a$ for the content order and $g'_a$ for the adjusted
contact after subtracting the degree-one contributions and taking
positive part. The same hit inequalities give, for some $E$,
$$
 \sum p_a=A,\qquad
 \sum p_a g'_a\ge14D+A-4-U+E,\qquad
 \sum h_a+F\le E\le D+e ,
$$
where $F=\deg_{(1,D)}P-9D$. In particular
$\deg P_9\le F$, $\deg P_8\le D+F$.

Call a site good if $P(a,Y)$ is a nonzero multiple of $(Y-y_a)^9$,
and put $b_a=0$ there and $b_a=1$ elsewhere. There is a direct
improvement in the third local bound from the stopped argument:
$$
 g'_a\le h_a+6-L_6(h_a)+9-b_a,
 \qquad L_6=(6,3,2,1,1,1,0,\ldots).
$$
Indeed take the least ordinate exponent at parameter order $h_a$.
Every primitive specialization is nonzero by primitivity. The
degree-one contributions cancel, leaving the order of $P(a,Y)$
at $y_a$, which is at most $9-b_a$. The right side stays nonnegative
under truncation. In particular at good sites the ordinate is
$-P_8(a)/(9P_9(a))$. Any retained word $f$ has
$9P_9 f+P_8\ne0$ of degree at most $D+F$, so its marked hits give
$$
                         \sum b_a + F\ge A-D.                 \tag{1}
$$

Set $q=30$, $c=q(61/100)^2$, $s=9-2q(61/100)$,
$w=244/100+4/q$ and $\delta=59/100$. At every site
$$
                   p_a g'_a +\delta b_a\le
                   c+s p_a+q p_a^2+w h_a .
$$
For $h=0,\ldots,6$ take the ceilings $(9,13,15,17,18,19,21)$,
subtracting $b$ only at $h=0,1$. For these ceilings $g$ one has
$c+w h-\delta b\ge(g-s)^2/(4q)$ by direct calculation.
Beyond six the ceiling increases by one per unit and $w>1$.
Now $w-1\ge\delta$. Summation using (1) forces
$$
 14D+A-4-U+\delta(A-D)
     \le cn+sA+qMn+(w-1)(D+E_*).
$$
The left side exceeds the right by $23180468417/2500$. Thus every
distribution on the retained tight words has second moment above
$M$. Use the same weighted comparison and population charge as
in the earlier proof.

## Remaining schedule and exact checks

Use [the half-rate shift schedule](shift-half.md) at the new $A$,
without puncturing or decreasing the degree. Keep the two supports
in its table, denoting its first support by High. Make these changes.

* For lower grade 57 use the trace argument above through $E_*$,
  then High with slope $4/3$. At lower grades at least 58
  use the prior dual tests through $457900000$, then High with
  lower grade 58 and slope $6/5$. In both cases the slope times
  $D$ is at most the threshold plus $\gamma$. The normalized floors
  on the two High tests are 4793 and 4068. The other bands and the
  weighted and non-tight tests remain as before.
* For $(21,7,1,63)$ use High with the same slope $9/26$. Its
  normalized floor is 7. High's weight and total degree caps are
  within Linear's, so the existing charge still applies. The
  larger last exponent cap enters only the rank and width checks.

All other tests, including the three stopped comparisons, use the
previous supports and the new agreement count. The largest rounded
population is $153456709919508320468928323120189741449$, below the
minimum budget $154095187621958656428822154526901524485$. The
[scalar reduction](syndrome-depth.md#the-decision-test) applies
since $(n-A)(\lfloor p/2^{128}\rfloor+1)<p$.
Run with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/trace_half.py

For the underlying length estimate see the
[weight-eight certificate calculation](trace-bands.md).
