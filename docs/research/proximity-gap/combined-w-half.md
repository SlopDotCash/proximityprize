# Half-rate safety at 723,050,000 agreements

For $n=2^{30}$, $k=2^{29}$, any injective grid over a prime field
of size $p\ge P_{\rm BLS}$ and any positive interleaving width,
a ball of **350,691,824 errors** around any word contains at most
$\lfloor p/2^{128}\rfloor$ codewords. Thus the first failing error
count is at least **350,691,825**, improving the
[previous floor](short-tuples-half.md) by 10,000. This is a written
proof with an [arithmetic verifier](../../../scripts/probes/fourth_order_lists/combined_w_half.py).
The full Lean proof and exact threshold remain open.

## Where the gain comes from

A large primary space can force all but a small part of the list
onto a single irreducible equation. The final comparisons depend
on that equation's leading coefficients. A strategy of treating
all the words with a single contact cutoff can lose information
at both ends. A word with high contact is expensive for interpolation,
but then the distribution of its hits and those of other high-contact
words must depart from uniformity. We use different thresholds where
the two estimates trade places. In one case the same method already
works at 722 million agreements, leaving slack elsewhere in the proof.

## Covering the remaining alternatives

Suppose more than the budget have at least $A=723050000$ joint hits.
Apply [the revised primary reduction](primary-next-half.md), including
its passage to scalar polynomials over the packed field, its initial
exception charges and its exclusion of split products. A single
irreducible fourth-order factor must carry at least
$$
 152824376255419120230302342673215566937
$$
remaining regular trajectories. All satisfy the same factor with
nonzero separant. Its primitive representative has discounted
degree $\Delta$ with $\Delta+4<p$. Write $(q,w,d)$ for its last
degree, derivative weight and total jet degree.

Here are all 32 triples, grouped by the proof used. The two caps
are upper bounds on sums of degrees and derivative weights across
proper sections on that factor. Exceptions are words outside those
sections. Only one row needs to be paid.

| $q$ | $w$ | $d$ | Proof | Aggregate caps | Exceptions |
|---:|---:|---|---|---:|---:|
| 1 | 8 | 17–20 | [Linear](linear-last-half.md) | $(3400000,1965150)$ | 14 |
| 1 | 9 | 11–16 | [Both last degrees](nine-both-half.md) | $(6897440,3748800)$ | 14 |
| 1 | 10 | 8–10 | [Linear](linear-last-half.md) | $(3400000,1965150)$ | 0 |
| 2 | 8 | 12–20 | [Leading factors](quadratic-factors-half.md) | $(1035264,553728)$ | 19 |
| 2 | 9 | 7–16 | [Both last degrees](nine-both-half.md) | $(690176,368640)$ | 14 |

For $(1,8,17)$ one can forget 1,050,000 of the marked hits per
word and use [eight contact ranges](seventeen-ranges.md). That
argument counts all regular solutions with the reduced number of
agreements. It requires no inherited lower contact bound on the
smaller marking. The quadratic estimate also works at every ordinate
degree allowed by the jet cap. Both weight-nine tests cover the entire
grade range. This avoids carrying any optional upper grade restrictions
from an earlier agreement count.

Every row fits the aggregate pair $(6897440,3748800)$ and at most
$n^2$ exceptions. Use the regular proper-section count of the primary
reduction, with first filtration degree 20, 16 or 11 at weight 8,
9 or 10 respectively. Including the prior charge and exceptions, the
largest of the three ceilings is
$4945361542534192217141688588391577859$. The larger ceiling among
all alternatives, including the earlier isolated cases, is
$148794354107775157437565247255553512301$, leaving
$5300833514183498991256907271348012184$ below the minimum budget.
This contradicts overflow. Subtracting the required agreement count
from $n$ gives the claimed safe integer radius.

Run from the repository root with assertions enabled. The command
replays the primary, the two moment calculations, both linear
certificates and the exact set equality for the table.

    python3 -B scripts/probes/fourth_order_lists/combined_w_half.py
