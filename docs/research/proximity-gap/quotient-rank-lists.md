# Counting complete agreement fibres by a single rank

[QuotientRankLists.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuotientRankLists.lean)
gives an upper bound for an arbitrary received word on a union of full power
fibres. It applies to a list after fixing shared agreements and a common
mask. No restriction on the characteristic is required. The existence of
the full distinct fibres is a hypothesis.

## Matrix determined by the centre

Let $D(i,z)$ enumerate distinct points of a field, with $z$ ranging over
$h$ positions and $D(i,z)^h=a_i$ for distinct labels $a_i$. Keep an
ordinary set $S$ of $s$ labels. Let $w$ be any received word, $C$ a
set of fewer than $k$ fixed agreements outside the ordinary fibres, and
$B$ any mask. Write $Z_A(X)=\prod_{x\in A}(X-x)$ and let $f_0$ interpolate
$w$ on $C$. Put
$$
 W(x)=Z_B(x)\frac{w(x)-f_0(x)}{Z_C(x)},\qquad
 d=k-|C|+|B|.
$$
For each polynomial $f$ of degree below $k$ agreeing on $C$, call a fibre
good when $f$ agrees with $w$ on every coordinate outside $B$. On such
a fibre $W$ agrees everywhere with $P_f=Z_B(f-f_0)/Z_C$, an injective
transformation of the candidate list with degree below $d$.

Choose $j$ with $jh>d$. The column for label $i$ contains the $j-1$
entries $a_i^r$ for $0\le r<j-1$, followed by
$$
 \sum_z \frac{D(i,z)^l W(D(i,z))}
                  {\prod_{z'\ne z}(D(i,z)-D(i,z'))},
 \qquad 0\le l<jh-d .
$$
The denominator equals the derivative of $X^h-a_i$ at $D(i,z)$ by
factorization. The Lean proof uses the product directly. If the rank
is at least $j-1+R$ and $\ell_f$ counts good ordinary fibres, then
$$
 \sum_{f\in L}\binom{\ell_f}{j}\le\binom{s-R}{j}.
$$
In particular, $\ell_f\ge t$ for every $f$ gives
$|L|\binom tj\le\binom{s-R}{j}$. The declarations are
`masked_bound` and `many_hits`. The unmasked version `interleaved_bound`
stacks the columns from all channels, since all channels have the same
dependence coefficients on a common good set.

## Proof

For any $j$ good labels $T$, the coefficients
$c_i=1/\prod_{i'\in T\setminus\{i\}}(a_i-a_{i'})$ are all nonzero and
annihilate every row on $T$. For the first rows this is the leading
coefficient formula for Lagrange interpolation at $j$ labels. For the
remaining rows apply the same formula at all $jh$ points to $X^lP_f$
of degree at most $jh-2$. Grouping the product of point differences by
fibre gives the within-fibre denominator times $1/c_i$. This proves
`dependence`. Also $jh$ distinct hits uniquely determine $P_f$, so two
different candidates never charge the same $T$.

The counting step `cyclic_bound` works for any family of $j$-sets where
each selected vector lies in the span of the other selected vectors
modulo an initial subspace $U$. Measure rank by the dimension gained
over $U$. Select a column $x$ in any member. Deleting $x$ preserves
rank because the remaining columns of that member span $x$ modulo $U$.
This bounds the sets missing $x$ by $\binom{s-1-R}{j}$ inductively.
For the sets containing $x$, erase it and add its vector to $U$. The
rank gain drops by at most one, and the erased sets still satisfy the
span condition. This gives $\binom{s-1-R}{j-1}$. Pascal's identity
finishes the proof. Neither global independence of small subsets nor
an assumption on cancellations of mixed partial derivatives is needed.

## Sponsor consequences and limitations

For lists larger than the BLS scalar budget with $\ell_f\ge j$,
`sponsor_rank` gives these upper bounds on the rank surplus over $j-1$.

| Ordinary labels | Test size | Maximum surplus |
|---:|---:|---:|
| 254 | 130 | 85 |
| 511 | 132 | 340 |
| 255 | 33 | 49 |
| 511 | 33 | 305 |

The cutoffs use exact comparisons in `sponsor_arithmetic`. For instance,
at rate one eighth, $h=2^{22}$, $k=32h$, $|C|=h-1$ and $|B|=7$
give $d=31h+8<33h$. On 255 ordinary fibres, 33 good fibres per
candidate force rank at most $32+49=81$ for an over-budget list.

The bound gives no guarantee that a large unrestricted list has shared
agreements, a common small mask or enough good fibres. It therefore
does not fix an unrestricted first-failure integer. The further
decomposition into a common polynomial plus low-rank quotient functions
is outside the Lean result here.
