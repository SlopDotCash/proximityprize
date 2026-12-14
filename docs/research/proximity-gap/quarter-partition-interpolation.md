# Recovering the partition from a large common factor

For the [quarter-rate successor](quarter-successor-split-pencil.md),
there is an elementary uniqueness theorem for each fixed unlabelled
union. With $m=268435454$, the three parts together use **805,306,362**
sites. If two pencils on those sites share **357,913,937** units
of their source ramification divisors, their unordered partitions
coincide. In particular a prescribed set of that many distinct
critical points suffices. This allows nearly a third of the full
ramification to remain unspecified.

The [Lean theorem](../../../ArkLib/Research/ProximityGap/Frontier/SplitPencilUniqueness.lean)
proves the polynomial version for any field of characteristic
different from three. It includes the exact degree and site count
at the designated length. The geometric interpretation of the
common factor and the reduction of an MCA failure to a pencil are
written. This result does not decide whether any pencil exists.

## Polynomial version

Let $D$ consist of $3m$ distinct roots of a polynomial $L$,
all simple. Consider two factorizations
$$
             L=c_i P_i Q_i(P_i-Q_i),\qquad i=1,2
$$
with each form of degree at most $m$. Suppose that for one common
polynomial $T$ the scaled Wronskians satisfy
$$
       c_i(P_i'Q_i-P_iQ_i')=T J_i,\qquad
                     \deg J_i\le g,\qquad 3g<2m .
$$
Then the two unordered partitions of $D$ by the zero sets of
$P_i,Q_i,P_i-Q_i$ are equal. The statement needs no hypothesis
on the shape of $T$ or the arithmetic of the sites.

For each factorization form the three polynomials
$$
          J_i(P_i-2Q_i),\quad J_i(Q_i-2P_i),\quad J_i(P_i+Q_i).
$$
At every $x\in D$, multiplying their values by $T(x)$ gives
$2L'(x)$ at the index of the vanishing factor and $-L'(x)$ at
the other two indices. In fact at $P_i(x)=0$ differentiation gives
$L'(x)=-c_iP_i'(x)Q_i(x)^2$. At $Q_i(x)=0$ it gives
$c_iP_i(x)^2Q_i'(x)$. At $P_i(x)=Q_i(x)$
it gives $c_iP_i(x)^2(P_i'-Q_i')(x)$. These identities also imply
$T(x)\ne0$. The two responses differ because $3L'(x)\ne0$.

Each of the three parts has size at most $m$ by the degree
bound, and together they cover $D$. For each part $A$ of the first
partition, choose a part $B$ of the second meeting $A$ in at
least $|A|/3$ sites. On the intersection and outside the union
the two corresponding polynomials agree. This gives at least
$$
          3m-|A|-|B|+2|A\cap B|\ \ge\ 5m/3
$$
distinct points, strictly more than their degree bound $m+g$.
They coincide identically, so the two sets of sites giving the
distinguished value coincide. Interchanging the pencils proves
equality of the sets of parts.

## Ramification and the remaining question

A separable degree-$m$ rational function with three specified
simple fibres at finite sites can be normalized to the above
factorization by moving the three targets to $0,\infty,1$.
In characteristic zero or above $3m$ the homogeneous Wronskian
of degree $2m-2$ records its ramification divisor. This follows
by differentiating in a finite target chart and switching chart
at a pole. A common sub-divisor of degree $t$ therefore gives the
two residual degrees at most $2m-2-t$ after dehomogenization,
including when the sub-divisor contains infinity. For the specified
$m$, the degree allowance in Lean is $178956969$.

The [four-coordinate Wronskian](shared-critical-pencil.md)
and [cubic surface tangent](quarter-cubic-tangent.md) give sharper
written bounds. The latter needs just **345,131,296** common units
at this degree. Both still compare pencils over the same union.
The [Cauchy test](quarter-cauchy-ramification.md) can search without
labelling the union first. For a prescribed parity profile the
critical sites of even local degree each contribute at least one
common unit, so the uniqueness estimate applies to these profiles
as well. Neither the union nor the profile is given by the
operational MCA input.
