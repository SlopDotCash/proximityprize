# Counting bad challenges with one additional derivative

For $n=2^{30}$, tolerance $2^{-128}$ and prime $p\ge P_{\rm BLS}$, the first
MCA failure on any injective evaluation grid satisfies the following bounds.
Interleaving stability extends them to every positive width.

| Rate | Required agreement $A$ | First failure at least | Gain over the [shortened cuts](sponsor-mca-interpolation-progress.md) |
|---|---:|---:|---:|
| $1/2$ | 733,202,552 | **340,539,273** | 247,394 |
| $1/4$ | 489,941,524 | **583,800,301** | 308,867 |
| $1/8$ | 327,989,645 | **745,752,180** | 314,628 |
| $1/16$ | 220,596,046 | **853,145,779** | 465,268 |

This is a written proof with an [integer verifier](../../../scripts/probes/probe_mca_prolonged_jets.py).
The geometric argument has no Lean verification here. The four thresholds
are safety bounds, and the two smaller benchmark primes are outside the
range.

## Why keep one more derivative?

Suppose many scalar challenges give polynomial solutions of a second-order
differential equation $G=0$. A solution determines its third derivative
by implicit differentiation wherever the separant $S=G_{U_2}$ is nonzero.
Eliminating that third derivative immediately has a cost. Each further
differentiation then differentiates a rational expression and substitutes
a fraction for the third derivative. In the [earlier argument](sponsor-mca-interpolation-progress.md#2-a-common-degree-for-all-jet-equations)
this costs nearly two powers of $S$ per Taylor coefficient. Three successive
cuts amplify this cost by a factor of eight.

Instead, take the graph of the third derivative. Its equation is linear
in that derivative. On the graph, the only substitution requiring a
denominator is the one for the **fourth** derivative. The denominator is
still $S$ and is independent of the added coordinate. This saves one
power per differentiation. The graph multiplies the degree bound by
four, which leaves an overall saving. The jet order used for interpolation
remains two throughout. Two other details matter for the numerical result.
An entire line of exceptional solutions has substantial degree in the
scalar coordinate, and we can cap the exponent of the highest derivative
in the local rank calculation.

This is an application of the usual prolongation of a differential
equation and the Segre embedding. The particular comparison here is to
the degree charge of the earlier MCA calculation. We have no general
priority claim for these techniques.

## 1. Interpolation with one more exponent constraint

Use sections 1 and 6 of the [shortened-cut proof](sponsor-mca-interpolation-progress.md)
with each row $(m,W,l,v,H)$ of the verifier. In addition to the old
bounds, impose $b_2\le l$. Translation in $U_0$ preserves this bound.
For degree $t$ write $P(t,j)$ for the number of monomials $u^{b_0}v_1^{b_1}w^{b_2}$
of index $b_1+2b_2<j$. Use zero at negative degree. The new count is
$$
         C(t,j,l)=P(t,j)-P(t-l-1,j-2l-2).
$$
Indeed the removed monomials are divisible by $w^{l+1}$.
Thus the source slice has $C(t,W+1,l)(mA-(k-1)t)$ columns per allowed
scalar exponent. As before there are $H+1-t$ scalar exponents.

In a block of shift $s$, the column count is $C(t,W+1,l)-C(t,-s,l)$.
The two unrestricted output counts give the row bound
$P(t,m-t-s)-P(t,-t-s)$. We also subtract a lower bound on the kernel
dimension from the column count and take the smaller bound on rank.
The kernel consists of forms with input index in $[a,W]$, exponent of
$w$ at most $l$, and output weight at least $c$, where
$a=\max(0,-s)$ and $c=\max(0,m-t-s)$. The output coordinates are
$(u,v_1,w)=(V-B+E,V,B)$ of underlying weights $0,1,2$ on $(V,B,E)$,
as in the [line and conic argument](mca-line-conic-rank.md).

For a lower bound on nullity we may choose **any** products of the
following factors. The four entries after each factor are the minimum
and maximum input index, maximum exponent of $w$, and minimum output
weight.

| Factor | Minimum | Maximum | Exponent | Output |
|---|---:|---:|---:|---:|
| $u$ | 0 | 0 | 0 | 0 |
| $w$ | 2 | 2 | 1 | 1 |
| $v_1$ | 1 | 1 | 0 | 0 |
| $u-v_1$ | 0 | 1 | 0 | 1 |
| $u(v_1+w)-v_1^2$ | 1 | 2 | 1 | 2 |

Subtract the degree and the four entries from $t,a,W,l,c$, respectively.
Replace negative lower bounds by zero. Multiplication embeds the resulting
space into the old one. At any point we may return zero, or, for valid
nonnegative degrees and caps, return the larger of zero and
$$
            C(t,W+1,l)-C(t,a,l)-P(t,c).
$$
This follows by counting remaining columns and charging all low output
coefficients. The verifier chooses factors by the restriction tests from
the line and conic proof and two further lines through $[0:0:1]$.
No optimality or assertion that the factors are forced is needed.
It tests the resulting rank bounds against 20,666 actual matrices over
$\mathbb F_{65537}$.

The resulting strict interpolation surpluses give one equation per
profile, vanishing identically on every witness by multiplicity and the
degree bound. They hold for arbitrary received rows.

## 2. The graph and the Taylor cut

Use the common divisor and residual construction of the shortened-cut
proof over $K=\mathbb F_p(X)$. Additivity of degree also applies to the
new cap $l$. Let $(W,l,v,H)$ be the coordinatewise minima. Only the
regular order-two part of the common divisor needs a new ambient space.
Let $G$ be the squarefree product of its order-two factors, and assume
it is nonconstant. Write $q=W+2$ and $a=l+2$. Embed the affine space
with coordinates $(Z,U_0,U_1,U_2)$ by all its monomials of scalar degree
at most $H$, total jet degree at most $v$, index at most $q$, and
exponent of $U_2$ at most $a$. The degree is at most
$$
            D_g=3H(2v-q)\big(q^2-(q-2a)_+^2\big).
$$
Here $q\le v$. The volume computation follows by removing the part
above $a$ in the last coordinate, a translate of the original region
with $q$ replaced by $q-2a$ and $v$ by $v-a$ when $q>2a$.
The Hilbert function argument of section 2 of the earlier proof applies.

The hypersurface $G=0$ is a linear cut in this embedding. Take its
product with a new affine line of coordinate $R$ representing $P'''(X)$,
using the Segre embedding. This has degree at most $4D_g$ since the
base has dimension three. Indeed the degree-$j$ Hilbert function of
the projective product is that of the base times $j+1$, multiplying
the leading coefficient in degree normalization by four. Now cut by
$$
   D_0G=0,\qquad
   D_0=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}+R\partial_{U_2}.
$$
This is linear in Segre coordinates. On $S\ne0$ the coefficient of $R$
is nonzero, so the cut is proper on every component used. The resulting
three-dimensional graph has degree at most $4D_g$. We always work with
closures for degree bounds and count only the chosen affine points.

Put $J=D_0^2G$ and $T=S D_0-J\partial_R$. The actual fourth derivative
equals $-J/S$, and differentiation along a witness is $T/S$. The
coefficients of $J$ in $R$ have base embedding degree at most one and
its $R$-degree is at most two. This is why both derivative caps were
increased by two. Each application of $T$ raises both degrees by at most
one. For the first assertion, partial derivatives preserve embedding
degree by downward closure, and $S U_1,S U_2,S,J$ have base degree at
most one. For the second, $\partial_R$ lowers $R$-degree before
multiplication by $J$. Crucially $D_0 S$ has base degree at most one
and $R$-degree at most one. Thus
$$
 P^{(3+i)}=M_i/S^i,\quad M_0=R,\qquad
 M_{i+1}=T(M_i)-i M_i D_0 S .
$$
Induction gives base degree at most $i$ and $R$-degree at most $i+1$
for $M_i$. These are identities at the witnesses, with no assertion
about solutions through other points of the graph.

With $h<k$ common agreement sites, use the old shortening by their
vanisher. It expresses agreement at the next site by a linear combination
over $K$ of $1,Z,P,\ldots,P^{(b-1)}$, $b=k-h$. Clearing
$S^{\max(0,b-4)}$ now gives degree at most $b$ in each factor, hence
at most $b$ in Segre coordinates by pairing factors and padding with
ones. The resulting cut is proper whenever some witness on the component
misses that site. Averaging as before gives the loss times degree bound
$$
      (k-h)\frac{n-h}{A-h}\le \theta=\frac{kn}{A}.
$$

## 3. The last component and the final count

Work with one bad witness per distinct scalar. On a component with
$h\ge k$ common agreement sites the affine message pair bound gives
at most $n-A+1$ witnesses. If there are at least two, $Z$ is nonconstant
on the component. Its degree in the chosen embedding is then at least
$H$. Indeed choose $H$ distinct values in its image over the algebraic
closure and cut by the product of their linear factors. That product
is one hyperplane in the embedding. The nonempty fibers are disjoint
closed subsets of the affine cut, so the total degree is at least $H$.
The same proof works in the earlier embedding and for every scalar
height at least $H$. In the profiles $H\theta\ge n-A+1$.

Consequently the induction on dimension gives $d\theta^s$ for a
degree-$d$ component of dimension $s$ on the graph, including dimension
zero by distinctness. For the earlier embedding use $d(2\theta)^s$
instead. This accounts for common sites even at the last cut.

Let $D_-,D_+$ be the earlier degrees $3H(W+1)^2(2v-W-1)$ at the
minimum and maximum profiles, ignoring the cap $l$. Number the
profiles so that the first has total degree bound $v$ and height $H_1$.
The following sum bounds the number of distinct bad scalars:
$$
 4D_g\theta^3+
 4H+(v+4)D_-(2\theta)^2+
 H_1+(v+1)D_+(2\theta)^2 .
$$
The first term covers the regular graph. The other common-factor
stages are precisely those of section 4 of the earlier proof.
With $u=2\theta\ge v$ their degrees cost at most
$D_-[u^2+u+v(u^2+u+1)]\le(v+4)D_-u^2$, in addition to $4H$ scalar
roots. In particular no division by $S$ is made on a singular witness.
The last two terms follow from intersecting the residual equations
before doing any Taylor cuts, as in the earlier proof. All inactive
higher jets may be kept in this two-dimensional intersection.

Run `python3 scripts/probes/probe_mca_prolonged_jets.py` for the
sixteen positive surpluses and the comparisons to
$\lfloor P_{\rm BLS}/2^{128}\rfloor$. The verifier compares rational
values before rounding. The polynomial factor and graph arguments
above are independent of the prime used for the small matrix control.
