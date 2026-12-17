# Low ranks on fibres bound the actual list

At half rate and **549453955 agreements** on the length-$2^{30}$ grid,
an over-budget BLS list must have difference rank at least two on
**at least 44 of the 128 fibres** of $X^{2^{23}}$. In particular, a
single affine family with rank at most one on any 85 fibres contributes
at most $146016723499094069932801591671397588091$ messages. The
received values and the hits within each fibre can be arbitrary.

The [normal frame](normal-frame.md) and [kernel slicing](kernel-slicing.md)
concern equations with simultaneous contact. Here one can discard a
family of extraneous solutions by counting only the actual list in
the family. To use this for an unrestricted list one would still need
to prove a suitable rank bound or a cover with small total cost.
Unlike the [complete-fibre test](quotient-rank-lists.md), the rank
hypothesis is about differences of messages.

## Rank over the quotient variable

Take $n=Nh$ distinct sites in $F$ partitioned into $N$ full size-$h$
fibres of $Z=X^h$. This holds on a multiplicative coset of order $n$.
Write $k=dh\le n$, $D=k-1$, and $A\ge k$. Take a finite family of
distinct degree-at-most-$D$ messages with at least $A$ hits apiece on
one received word. Let $U$ be the $F$-span of all differences,
$r=\dim_F U$. A singleton costs one, so suppose $r\ge1$. Let $\rho_a$
be the rank of restriction of $U$ to the fibre over $a$, i.e. the
dimension of the space of vectors of values there.

Represent a polynomial by its unique column of $h$ polynomials in $Z$
via $f=\sum_{j<h}X^j f_j(X^h)$. For $f\in U$ all entries have degree
below $d$. The column rank over $F(Z)$ of a basis of $U$ is denoted
by $R$. Equivalently this is the dimension of the span of the
differences over $F(X^h)$ in $F(X)$. Indeed the powers $1,\ldots,X^{h-1}$
form a basis, by grouping exponents after clearing denominators.
The specialized rank at $Z=a$ is exactly $\rho_a$ by Vandermonde on
the fibre, so $\rho_a\le R$. We have
$$
 R\le r\le dR-\sum_a(R-\rho_a).                               \tag{1}
$$

To prove the upper bound, project onto $R$ rows preserving rational
rank. This projection is injective on the rational span. Among the
projected columns take an invertible polynomial matrix $B$ of size
$R$, with inverse over $F(Z)$. Let $W_a\subset F^R$ be the projected
column space at $a$. The map on polynomial vectors of degree below $d$
to $\bigoplus_a F^R/W_a$ by evaluation and reduction is onto.
Indeed first realize any tuple by an unrestricted interpolation $v$.
Subtract $B$ times the polynomial part at infinity of $B^{-1}v$,
taken componentwise. This leaves the tuple unchanged. The remainder
is polynomial and has degree below $d$ since each strictly proper
rational part has order at least one at infinity and $B$ has entries
of degree below $d$. The projected $U$ lies in the kernel, proving
(1) since $\dim W_a\le\rho_a$.

## Counting by successive hits

Define
$$
 P_R(r)=\prod_{j=0}^{r-1}
 \frac{n-D+h\lfloor j/R\rfloor}{A-D+h\lfloor j/R\rfloor}.
$$
The population is at most $\lfloor P_R(r)\rfloor$.

Indeed any subfamily of affine dimension $i>0$ has rational rank at
most $R$. Suppose it has $c$ constant sites, including any constant
misses. Divide all differences by the product of the corresponding
$c$ linear factors. This preserves rational rank, since multiplication
by a common nonzero rational function is $F(X^h)$-linear and invertible.
The divided polynomials have degree at most $D-c$. Projecting again
to independent rows gives
$$
 i\le R(1+\lfloor(D-c)/h\rfloor),\qquad
 c\le D-h\lfloor(i-1)/R\rfloor .
$$
At a nonconstant site, imposing a hit cuts the affine span properly
or gives the empty set. By induction at most $P_R(i-1)$ messages hit
there, since the product is nondecreasing in dimension. For $M$
messages, $M(A-c)\le(n-c)P_R(i-1)$. The ratio $(n-c)/(A-c)$
increases weakly with $c$, proving the bound from $P_R(0)=1$.
This refines the [affine cut](saturated-list-pencils.md#affine-rank-from-shortened-pair-counts)
by using the quotient rank after every shortening.

For arbitrary finite positive interleaving width, pack the message
and received rows with successive powers of one indeterminate and
work over the rational function field. Distinctness and hits are
preserved. A bound on the rank of the original vector-valued
differences restricted to a fibre implies the same bound after
packing by linearity. All preceding arguments work over that field.

## Uniform checks

Suppose at least $q\ge d$ fibres have rank at most $b$. The positive
ranks to test and corresponding dimension caps follow from (1),
$$
 1\le R\le\min\left(h,\left\lfloor\frac{qb}{q-d+1}\right\rfloor\right),
 \qquad r\le dR-q(R-b)_+ .
$$
Use the maximum of the resulting integer population bounds. Any
known individual ranks can instead be charged directly in (1).
The table uses the [common construction counts](grand-list-experiments.md#what-still-needs-a-proof)
at $n=2^{30}$ with one additional agreement. All bounds are below
$\lfloor p_{\rm BLS}/2^{128}\rfloor$ and hence suffice for the same
restricted families at all larger sponsor primes. The final column
is the number of families that can be covered by this estimate at
the BLS budget, allowing overlaps. The pair $(R,r)$ indicates the
maximizing rank and dimension cap.

| Rate | $A$ | $N$ | $q$ | $b$ | $(R,r)$ | Population at most | Families |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 549453858 | 64 | 33 | 1 | (8,25) | 894760385091186704673222244366594 | 172219 |
| 1/2 | 549453858 | 128 | 85 | 1 | (2,43) | 146027113999708403420080665188637295383 | 1 |
| 1/4 | 278921216 | 128 | 34 | 1 | (4,26) | 51976826649836919177417349726392490425 | 2 |
| 1/8 | 142606336 | 128 | 16 | 1 | (16,16) | 613038206198156621094177354701413 | 251363 |
| 1/16 | 71303168 | 256 | 16 | 1 | (16,16) | 121165287625610887854378913786434520381 | 1 |
| 1/16 | 71303168 | 128 | 9 | 2 | (4,14) | 983952594919469606769022305 | 156608345175 |

At the BLS-specific half-rate count in the introduction the same
128-fibre check with $q=84$ would exceed the budget. This identifies
a limit of the estimate, without asserting that such a list exists.

## A sharper count for one rational direction

At $N=128$, $k=64h$, $A=549453955$, suppose $R=1$. This holds in
particular if 127 fibres have rank at most one, since (1) gives
$r\le127-63R$. All differences belong to $H(X)F[X^h]_{<t}$ for
some $H\ne0$ and $1\le t\le64$ with $\deg H\le D-(t-1)h$.
Indeed divide a nonzero column by the gcd of its entries. Every
polynomial column on that rational line is a polynomial multiple
of this primitive one, by Bézout. Take $H$ represented by the
primitive column and $t$ one more than the maximum multiplier degree.

Independently sample one uniform site in each fibre. For a fixed
message let $z_a$ be the fraction of the fibre where it hits and
$H$ does not vanish. Then
$$
 \sum_a z_a\ge (A-\deg H)/h\ge t-1+(A-D)/h .
$$
The expected number of $t$-subsets of sampled fibres with such hits
is the elementary symmetric sum of order $t$ in the $z_a$. Minimize
at the stated lower total by monotonicity, then push pairs of
fractional entries to the boundary preserving their sum. This does
not increase the symmetric sum since the coefficient of their
product is nonnegative. As $1<(A-D)/h<2$, this leaves $t$ ones and
one fractional entry, giving at least $1+t((A-D)/h-1)$.
Each sampled $t$-subset serves at most one message because a
difference with those zeros has a multiplier of degree below $t$
vanishing at $t$ distinct quotient points. Hence the population is
at most
$$
 \max_{1\le t\le64}\left\lfloor
 \frac{\binom{128}t}{1+t((A-D)/h-1)}
 \right\rfloor=725770155553428100798824961374652798 .
$$
Thus 212 such families fit in the BLS budget. They may use different
affine shifts and multipliers. The power family of kernel slicing
has rank one on the 64-fibre quotient and also on this finer quotient.

Run the [exact arithmetic checks](../../../scripts/probes/fibre_difference_rank.py)
with assertions enabled.

    python3 -B scripts/probes/fibre_difference_rank.py
