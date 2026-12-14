# Length bands on a weight-eight block

The [integral certificates](../../../ArkLib/Research/ProximityGap/Frontier/TraceBands.lean)
verify the six rows of the length table of
[the hit-moment proof](linear-hit-moment.md#a-local-estimate-sensitive-to-length).
They apply also to the [repeated cubic comparison](deep-cubic-half.md)
used by [the simultaneous schedule](simultaneous-half.md). The argument
does not depend on an agreement count. It needs only that $637560$
is nonzero in the coefficient field, as holds in the sponsor range.

Use the translated block of total degree $j+r$ and weight minus
parameter exponent $8-u$. After setting $H_0=1$, index monomials by
the four positive exponents. An exponent vector $f$ of weight at
most eight and last entry at most one indexes a column. To extract
row $e$ of
$$
             \prod_{i=1}^4(1+H_1+\cdots+H_i)^{f_i},
$$
choose the factors supplying $H_4$ first, then $H_3,H_2,H_1$ in
that order. The coefficient is
$$
       A_{ef}=\prod_{i=1}^4
       \binom{\sum_{m\ge i}f_m-\sum_{m>i}e_m}{e_i}.
$$
Exhausting an eligible set too early gives zero; the Lean formula
uses truncated subtraction since a previous factor is already zero.
[The polynomial calculation](../../../ArkLib/Research/ProximityGap/Frontier/TraceExpansion.lean)
extracts the same formula in an iterated polynomial ring.

Let $e$ be a weight-eight row of shortest length $r$ with nonzero
coefficient in the block. Thus every shorter weight-eight row vanishes.
All rows of weight less than $8-u$ vanish because the parameter
exponent must be nonnegative. In contact order $g$ each contributing
column satisfies $w(f)+u+j+r\ge g+8$. If
$g>j+r+u-L_r(u)$, all these columns have $w(f)\ge9-L_r(u)$.
For zero loss this is impossible. For positive loss the certificates
give $637560 A_{ef}$ as a fixed integral combination of forbidden
rows for every such column. The combination is taken over columns
with arbitrary field coefficients in the theorem. The top coefficient
would vanish, a contradiction.

The sparse integer combinations were obtained by rational row
elimination with the coefficient convention of
[the earlier probe](../../../scripts/probes/fourth_order_lists/linear_hit_moment.py).
There are 52 columns and 67 pairs of target and parameter order.
The kernel checks the combinations themselves, without requiring a
trust assumption on pivot selection. This formalizes the length
inequality on the specified blocks. Grouping the full jet polynomial
into the blocks and proving the hypotheses from the global contact
condition remain separate.

[Contact from translated blocks](../../../ArkLib/Research/ProximityGap/Frontier/TraceBandLink.lean)
combines this calculation with the
[primitive coefficient](../../../ArkLib/Research/ProximityGap/Frontier/TracePrimitive.lean)
at length six. The ceiling used in the trace estimate is conservative
by one at orders four and five, so the comparison uses an inequality.
