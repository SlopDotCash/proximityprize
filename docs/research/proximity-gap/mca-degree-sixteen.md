# Two degree-sixteen comparisons at half rate

At length $2^{30}$ and dimension $2^{29}$, **344,860,229 MCA errors
are safe** at tolerance $2^{-128}$ for every positive width and
injective grid in a prime field of size at least the BLS12-381 scalar
prime. This raises the written first-failure lower bound to
**344,860,230**, adding 3,405 safe errors beyond
[partial restoration](mca-partial-restoration.md). The argument
gives a lower bound whenever a first failure exists.

The earlier calculation ran out of room on a regular factor of
degree 16 and index five. A larger source there exposes a second
constraint at the same degree and index six. We enlarge both sources
and pay for the resulting fees. Lowering the number of agreements
also affects the primary height and the order that can be recovered
on several removal steps. The changes and full accounting follow.

## Primary and removal

Use the [partial restoration proof](mca-partial-restoration.md),
including the complete original nonjoint supports, division by
primitive factors, order-product estimate, both jump loci and
disjoint index reservation. Set
$$
 n=2^{30},\qquad k=2^{29},\qquad D=k-1,\qquad
 A=728881595,\qquad \gamma=A-D=192010684.
$$
Keep the same 116-fold primary and all its constraints except that
the total height H increases from 5088 to **5118**. This gives
$$
 (N,J,R)=(5940293160,549401603786,193059038844),\qquad
 116 A N-DJ-nR=56936998982698.
$$
At height 5117 the last difference is $-21552031434569$. Use 5118
throughout the dependent embeddings, price maxima, scalar-end allowance
and Bézout check. In particular $5118\cdot1280000<p$ still permits
the separable plane calculation. The height cut at 1000, degree cut at
28 and terminal height cap 999 are unchanged.

For the rule named Both, keep the lower corner $(3,12,7)$ and height
1280000, increasing W from 2280 to **2288**. This preserves positive
dimension for the joint degree and index removal. All other auxiliary
sizes and delay lengths stay as before. The auxiliary jet caps
$\lfloor(mA-1)/D\rfloor$ for $m=4000,8000$ are still 5430 and 10861.
Using [the division inequality](mca-partial-restoration.md#the-division-estimate)
with the new $\gamma$ and recomputed debts gives the following
orders in the predecessor's rule order.

| Rules | Orders |
|---|---|
| Height, Degree, Index, Both | 11, 6, 5, 1 |
| 10–15, 16–25, 26–33 | 12, 34, 46 |
| 34–45, 46–52, 53–56, 57–59 | 89, 98, 101, 103 |
| 60–62 short, low, remaining | 104, 107, 120 |
| 63–64 short, low, remaining | 105, 108, 121 |
| 65–67 short, low, remaining | 105, 108, 121 |

In particular the delayed 60–62 case uses $b=120$ instead of 121.
Recompute $j=\lceil t^2/b\rceil$, $\lambda=t-j$ and the discount
denominator $b-t$ at every $0\le t\le20$. The
[product of orders proof](mca-partial-restoration.md#product-of-orders)
only requires $b>20$ in these cases. The graph directions, chamber
tests and prices use the resulting parameters.

## Terminal comparisons

Keep the [signed criterion](mca-full-variations.md#signed-comparison-for-the-regular-assignments)
and all thirteen rows of partial restoration except rows 6 and 9,
numbered from zero. Both replacements use the direct test (S) for
$d=16$, with no fourth grade and with the following explicit
parameters. Here a is source height and L is the last exponent cap.

| Row | w | a | V | W | L | $\theta$ | $B_0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 5 | 89500000 | 15120 | 7641 | 2330 | 300 | 14792 |
| 9 | 6 | 6880000 | 8384 | 3818 | 1159 | 144 | 7950 |

For the inherited routine use intercept offsets $m=11129,6192$
and reduce $\lfloor K'/M\rfloor$ at height 999 by 16 and one
respectively. Then $B_0=m+\lfloor(12210\theta+500)/1000\rfloor$.
The signed space takes V as an independent cap. Its local cutoff
is $B_0-\theta r$ for site order $0\le r\le d+w$. In particular
the unsigned auxiliary cutoff $mA$ above plays no role in this
minor calculation. For each last exponent the same slope at heights
16 and 999 satisfies $0<\theta M\le K'$, and both cutoff and
surplus tests hold at both endpoints. Affinity in height covers
the whole interval. Using the old row 11 intercept reduction of
22 and the original Newton rows, the thirteen minimum margins in
units of agreements have floors

    18740 93223 157601 13024 90798 139372 8680
    75719 96390 0 16776 2747 351231

The minimum occurs on row 9, last exponent two, height 16 and site
order 12. Its numerator and slope in A are respectively
3399901350573013123936 and 3692787418887922297554. The adjacent
comparison at $A-1$ fails by 292886068314909173618. This is a limit
of the fixed parameters, with no claim of optimality.

## Degree and tolerance

Recompute all units at A, including $\tau=nk/A$ in the exceptional
surface estimates, the frozen charge and every terminal fee. Use
the [same allocation formula](mca-partial-restoration.md#adding-the-cases).
In particular charge the large factor at actual index e, and terminal
indices of total z leave at most $67-e-z$ for the other factors.
The maximum of the 2,279 totals occurs at index 59 with terminal
row 9. Including the two reserves it costs

    153743555235005277499657526756578529326

leaving 351632386953378929164627770322995159 below the integer
budget at the least allowed prime.

For an independently rounded upper bound, before terminal fees
and before spending their indices use $141861654\cdot10^{30}$
at $e\le62$ and $148025021\cdot10^{30}$ otherwise. Deduct
1238539323830046917141779910217477094 per terminal index, the floor
of the pooled unit price. Any pair of fees with total index at most
eight costs at most $11881902\cdot10^{30}$ after deduction. Above
62 only four indices are available and the net addition is at most
zero. Both upper bounds times $2^{128}$ are strictly below the
BLS scalar prime.

## Verification

Run the [exact arithmetic](../../../scripts/probes/probe_mca_degree_sixteen.py)
in a fresh process.

```sh
python3 -B scripts/probes/probe_mca_degree_sixteen.py
```

The options `--only costs` and `--only terminal` split the replay.
The former recomputes the primary, all 20 auxiliary comparisons and
the allocations, matching the Lean tables for dimensions, prices,
prefixes, marks and reserve. The latter recomputes 41,820 signed
comparisons covering every required index and degree, including the
two height endpoints, and checks the adjacent failure.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaDegreeSixteen.lean)
checks the numerical dimension tests, the critical comparison at
both agreement counts, prefix ceilings, pair bounds and the tolerance
implication. The exact population and rank computations, geometric
charges and reduction to these cases are inputs to this kernel check.
The safety bound remains a computer-assisted written result.
