# Half-rate safety at 723 million agreements

For **any injective grid** of $n=2^{30}$ sites over a prime field of
size $p\ge P_{\rm BLS}$, dimension $k=2^{29}$ and any positive
interleaving width, a ball of radius **350,741,824 errors** around
any word contains at most $\lfloor p/2^{128}\rfloor$ messages.
The first failing integer radius is at least **350,741,825**.
This improves the [previous written floor](combined-w-half.md) by
50,000. This is a written result with exact computational checks.
The exact threshold and a Lean proof of this floor remain open.

## Why the estimates fit together

The challenge is to bound the number of polynomial solutions of
the interpolation equations. A choice of the solution can change
which sites have high contact. The [December comparison](december-list-transfer.md)
suggests retaining the same data throughout a dimension calculation.
Here the primary step uses four interpolation spaces contained in
a single larger space. This gives one common cofactor, hence
contact restrictions that apply to every marking of the same word.
The frequency test then counts hits and misses on the same set of
high sites. In particular the weight-ten quadratic is excluded
without placing a separate hypothesis on its leading coefficient.

For individual factors we can choose a marking and keep it fixed.
The contacts that cost the most in an ordinary dimension estimate
force the hits to concentrate. A second interpolation with higher
orders at frequently hit sites takes advantage of that concentration.
The length of a shortest term controls how much concentration we
can prove. For weight ten, length ten is possible but it leaves at
most one ordinate letter in the coefficient. Removing single linear
factors leaves just one additional local calculation.

## Proof

Suppose more than the list budget have at least $723000000$ joint
agreements. Apply [the primary reduction](primary-below-half.md).
It includes conversion to scalar polynomials over the packed field,
the multiplicity-39 rank calculation, the excluded or singular
trajectories and the split cases. There must be a single irreducible
fourth-order factor with at least
$$
 152129538502644376565462292890637954974
$$
regular solutions. They meet the hypotheses of the following two
arguments. The table gives all triples of last degree $q$, derivative
weight $w$ and total degree $d$, and bounds on the sums of the
degrees and weights of the proper sections used on that factor.

| $q$ | $w$ | $d$ | Proof | Aggregate caps | Exceptional words |
|---:|---:|---|---|---:|---:|
| 1 | 8 | 17–21 | [Linear comparison](eight-linear.md) | $(3400000,1947150)$ | 15 |
| 1 | 9 | 11–17 | [Coefficient moments](terminal-below-half.md) | $(6897440,3748800)$ | 14 |
| 1 | 10 | 8–11 | [Coefficient moments](terminal-below-half.md) | $(6897440,3748800)$ | 14 |
| 2 | 8 | 12–20 | [Four intervals](terminal-below-half.md#a-fourth-interval-removes-a-hypothesis) | $(107584,58496)$ | 18 |
| 2 | 9 | 11–16 | [Coefficient moments](terminal-below-half.md) | $(690176,368640)$ | 14 |

In the four-interval row one may discard a million hits per word.
All excess bounds used there are proved on the reduced marking.
For the linear degree-17 case the same observation applies to
[the eight intervals](seventeen-ranges.md).

Each row fits the primary allowance $(100000000,60000000)$ and
$n^2$ exceptions. For the first filtration use degree $21,17,11$
at weight $8,9,10$, respectively. The maximum population ceiling
including all earlier charges is
$62985804167216346336665733242203749822$ in the table.
With the earlier isolated and split alternatives included, the
largest ceiling is $145359582759600281199703239634715861435$,
strictly below the minimum budget
$154095187621958656428822154526901524485$. This contradicts
overflow. The radius follows by subtracting the required agreements
from $n$.

The [combined verifier](../../../scripts/probes/fourth_order_lists/combined_below_half.py)
checks equality of the two sets of 31 triples and reruns the
numerical comparisons. Use assertions throughout.

    python3 -B scripts/probes/fourth_order_lists/combined_below_half.py
