# The half-rate list bound at 722,350,000 agreements

Let $n=2^{30}, k=2^{29}, D=k-1$. On every injective grid over
a prime field of order $p\ge P_{\rm BLS}$, for any received word
and any positive finite interleaving width, at most
$\lfloor p/2^{128}\rfloor$ distinct messages have at least
**722,350,000** joint hits. In first-failure terms this gives
**351,391,825** as a lower bound, an improvement of 32,500
over the [58-case proof](extended-722382.md).

This is a written proof with integer and rational certificates.
Lean checks the height inequality, the numerical reduction and
the final comparison under geometric hypotheses. The operational
first failure and its end-to-end formal proof remain open.

## What to preserve when the number of hits falls

At the previous marking we could rule out all but 58 types of
equation using their degrees. At the new marking, the six degree
tests at the old cutoffs fail with margins ranging from $-262171$
to $-2373808$ at weights eight through eleven. Tightening every
test would do more work than the argument needs. The local
coefficient may lose degree when individual roots are removed,
but division by the whole equation still pays its full degree.
This makes some of the extra cases cheaper than the old ones.

Two stubborn coefficient patterns at weight eleven explain the
other change. If the local comparison charges too much for the
degree in the grid variable, an upper bound on that degree is useful
precisely for those patterns. Each forces a high grade. An
interpolation test with both high grade and high degree in the grid
variable rules out this combination. We can use the resulting
height saving only where it was proved. This argument uses the
same equation throughout, allowing a different polynomial trajectory
as a witness in each comparison.

## Reduction and proof

Pack the interleaved rows by powers of a transcendental. This
preserves equality at each site, distinctness and the degree bound.
Suppose a list exceeds the budget. Marking 722 million hits per
message, the [residual argument](residual-synthesis.md) yields
one primitive irreducible fourth-order equation $H$ with at least
$$
 R=146759943553630590310599705471681762236
$$
regular trajectories from that list. There are 268 possible
triples $(q,w,d)$ of last degree, derivative weight and total jet
degree. The trajectories still have every original hit.

Use $A=722350000$ for the [six degree tests](outer-722350.md#six-degree-tests-and-one-grade-test).
For each test the cofactor charge is below $R$, so some trajectory
escapes that section. The resulting inequalities concern $H$
itself. All $R$ trajectories remain available. Exactly 68 triples
survive. In each row below choose the stated number of hits from
the original hits of each trajectory. The estimates hold for any
such marking.

| $w$ | $d$ | $q$ | Triples | Hits used | Upper bound on required charge |
|---:|---:|---:|---:|---:|---:|
| [8–10](outer-722350.md#weights-eight-through-ten) | 21–37 as specified there | 1 or 2 | 48 | 722350000 | 7757159263955670273527207422825267248 |
| [11](early-eleven.md) | 22–25 | 1 or 2 | 8 | 722349000 | 1273675679083042455075476075697930290 |
| [11](degree-26-half.md) | 26 | 1 or 2 | 2 | 722350000 | 41585717430359245963748439981424640000 |
| [11](late-eleven.md) | 27 | 1 or 2 | 2 | 722346876 | 43297655869568184513286316379495464960 |
| [11](late-eleven.md) | 28 | 1 or 2 | 2 | 722350000 | 58291022578424257196234280294023168000 |
| [12](early-twelve.md) | 22–23 | 1 or 2 | 4 | 722200000 | 1491186140998611539619884933396343513 |
| [12](outer-722350.md#weight-twelve-and-degree-24) | 24 | 1 or 2 | 2 | 722350000 | 3112045202298378966894069133947000198 |

The final row uses $\mu\le78$ from the weight-twelve primary test.
The degree-26 through degree-28 rows at weight eleven include their
own cofactor comparisons in the displayed maximum. For example,
in degree 27 a population larger than the displayed charge forces
grade at most 96, and $15e<8D$ at equality, where
$e=\Delta+11-27D$ and $\Delta$ is discounted degree. The signed
and moment tests under those restrictions give a still smaller
bound on the same population.

A fixed $H$ has just one triple. The maximum in the table is short
of $R$ by $88468920975206333114365425177658594236$. The required
population is impossible. Thus the list is safe through $n-A=351391824$
errors, proving the stated floor.

## Checks and remaining formal inputs

The [combined verifier](../../../scripts/probes/fourth_order_lists/combined_722350.py)
checks that the parts are disjoint and exhaustive, that the marking
counts fit and that all charges fit. The full option replays
the 722-million census and the arithmetic behind every row.

    python3 -B scripts/probes/fourth_order_lists/combined_722350.py
    python3 -B scripts/probes/fourth_order_lists/combined_722350.py --full

In [JointHeightBudget](../../../ArkLib/Research/ProximityGap/Frontier/JointHeightBudget.lean),
`height` proves the slope-dependent cutoff, `comparisons` checks
all twelve degree, grade and height tests, and `grades` extracts
the simultaneous restrictions. The kernel evaluates the filter
from 268 to 68 and the population ceilings **after** the cofactor
comparisons. The theorem `budget` uses a supplied residual
decomposition, dimension increments under escape from each cofactor,
and the geometric population estimates on those 68 triples.
In the [summation lemma](../../../ArkLib/Research/ProximityGap/Frontier/FocusedMass.lean)
$V(u)$ sums the dimensions for deficits $1$ through $u$, staying
constant past the last deficit. Likewise $M(l)$ sums the monomial
counts for shifts $1$ through $l$. The bound on the dimension at
one deficit therefore compares increments of these two functions.

The separate [four-observable argument](four-observables.md)
is independent of this proof. No assumption about a Hankel
determinant being nonzero is required for this bound.
