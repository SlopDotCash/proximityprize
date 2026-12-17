# How many large list classes can share a received word?

Fix the half-rate scalar problem on a multiplicative coset of size
$n=2^{30}$, $k=n/2$. Take a divisor $m$ of $k$ and $0\le r<m$.
Place two message polynomials of degree below $k$ in the same class
when they agree on all coefficients **outside** residue $r$ modulo $m$.
For $m=2$ and $r=0$ this fixes the odd part. A class has the form
$F(X)+X^rQ(X^m)$ with $\deg Q<k/m$.

At **722,283,000 hits**, the [coupled boundary threshold](joint-boundary-list.md),
the [Lean theorem `atBoundary`](../../../ArkLib/Research/ProximityGap/Frontier/FibreClassCounts.lean)
bounds the number of classes of size at least 10, 11, 13 and 16 by
**17, 5, 4 and 1** respectively. The forced shift agreements are
768,395,815, 784,885,460, 792,344,166 and 809,907,499. Use the same
parameters $t,q$ as in the next table. No geometric hypothesis from the
written list argument is needed for these class counts.

At the [joint caps threshold](joint-caps-half.md) of **722,292,558 hits**
on one word, the [Lean theorem `atJointCaps`](../../../ArkLib/Research/ProximityGap/Frontier/FibreClassCounts.lean)
gives the following bounds for each fixed $(m,r)$. The last two columns
give the parameters in (3) that exclude the next class.

| Candidates per class | Forced shift agreements | Maximum classes | $t$ | $q$ |
|---:|---:|---:|---:|---:|
| 10 | 768,451,570 | 17 | 18 | 12 |
| 11 | 784,938,029 | 5 | 6 | 4 |
| 13 | 792,393,868 | 4 | 5 | 3 |
| 16 | 809,958,475 | 1 | 2 | 1 |

For comparison, at least **722,350,000 hits** on a single word give the following
bounds for each fixed $(m,r)$. They also apply at larger hit counts.

| Candidates required in a class | Forced shift agreements | Maximum number of such classes |
|---:|---:|---:|
| 10 | 768,786,648 | 15 |
| 11 | 785,253,960 | 5 |
| 13 | 792,692,566 | 4 |
| 15 | 805,386,620 | 1 |

Uniqueness for 15 candidates holds down to **722,335,409 hits**.
The table bounds how often many messages can share the same fixed
coefficients. It leaves two quantities uncontrolled here, the size of a
possible exceptional class and the number of classes with at most nine
members. In particular the table gives no increase to the [written safe
radius](joint-boundary-list.md). The [multishift argument](fibre-multishift.md)
gives more information for classes of four or more candidates, while
the [unique difference theorem](../../../ArkLib/Research/ProximityGap/Frontier/ListSidon.lean)
also applies across classes and to interleaved words.

## Partial agreements on each fibre

Write $N=n/m$. Each $y=x^m$ indexes a fibre of $m$ sites. For a
fixed base $F$ and received word $U$ define
$$
 V(x)=(U(x)-F(x))/x^r,\qquad
 w_y(v)=\#\{x:x^m=y,\ V(x)=v\},\qquad E=\sum_{y,v} w_y(v)^2.
$$
The score of $Q$ is exactly $\sum_y w_y(Q(y))$. This counts individual
hits even on a fibre with several different values. If $L>0$ candidates
each score at least $a$, write $c_y(v)$ for their multiplicity at
$(y,v)$. Each pair agrees on at most $N/2$ fibres by the root bound.
Thus $\sum c_y(v)^2\le LN+L(L-1)N/2$. Cauchy applied to
$\sum w_y(v)c_y(v)\ge La$ gives
$$
                    2La^2\le E(L+1)N.
$$
[WeightedFibreJohnson](../../../ArkLib/Research/ProximityGap/Frontier/WeightedFibreJohnson.lean)
proves the weighted inequality. The construction of the class
certificate from actual polynomial hits is
[`ofQuotient`](../../../ArkLib/Research/ProximityGap/Frontier/FibreClassSeparation.lean).

## Comparing different classes

Let $\tau$ generate the order-$m$ subgroup. Write $S_F$ for the set of
sites where $V(x)=V(\tau x)$ and $s=|S_F|$. In each fibre, for every
$x,z$ the sum of the indicators of $V(z)=V(x)$ and $V(z)=V(\tau x)$
is at most $1+\mathbf1_{S_F}(x)$. Summing gives $2E\le m(n+s)$.
Together with the previous inequality this forces
$$
                  4La^2\le (L+1)n(n+s).                       \tag{1}
$$
See [FibreShift](../../../ArkLib/Research/ProximityGap/Frontier/FibreShift.lean)
and [LargeFibreClass](../../../ArkLib/Research/ProximityGap/Frontier/LargeFibreClass.lean).

For different classes with bases $F,G$, every site of $S_F\cap S_G$
is a root of
$$
            (F-G)(\tau X)-\tau^r(F-G)(X).
$$
The [polynomial](../../../ArkLib/Research/ProximityGap/Frontier/FibrePolynomial.lean)
has degree below $k$ and is nonzero by the
[coefficient test](../../../ArkLib/Research/ProximityGap/Frontier/FibreCharacter.lean).
Thus two classes cannot both have $s\ge 3n/4$. By (1) the sufficient
condition for uniqueness is $16La^2\ge7(L+1)n^2$. The smallest integer
scores meeting that condition are 722,354,741 for $L=29$ and
721,953,321 for $L=30$.

## A stronger bound from integer votes

We can charge the two ends of each edge $(x,\tau x)$ together.
Choose nonnegative integers $d,c,e$ such that for every integer $t\ge0$
$$
        dt+t\le t^2+c,\qquad 2dt+t\le t^2+2c+e.
$$
The choices below follow by completing the square and using
$(t-q)(t-q-1)\ge0$ for integral $t,q$.

| $L$ | $d$ | $c$ | $e$ |
|---:|---:|---:|---:|
| 10 | 7 | 16 | 24 |
| 11 | 8 | 20 | 32 |
| 13 | 10 | 30 | 50 |
| 15 | 11 | 36 | 60 |
| 16 | 12 | 42 | 72 |

Write $v=V(x)$ and $w=V(\tau x)$ on the fibre indexed by $y$.
If $v\ne w$, use the first inequality at each of the two vote counts.
If $v=w$, use the second once. At all remaining symbols use $t\le t^2$.
Since the votes sum to $L$ on every fibre, this yields
$$
 d\big(c_y(v)+c_y(w)\big)+L\le
      \sum_z c_y(z)^2 + 2c + e\mathbf1_{S_F}(x).
$$
Summing over all $n$ sites counts each hit twice. Each fibre appears
$m$ times. The upper bound on $\sum c_y(z)^2$ now gives
$$
             4dLa\le \big(L(L-1)+4c\big)n+2es.              \tag{2}
$$
See the [edge inequality](../../../ArkLib/Research/ProximityGap/Frontier/FibreEdge.lean),
[sum over sites](../../../ArkLib/Research/ProximityGap/Frontier/FibreEdgeSum.lean)
and [integral bound](../../../ArkLib/Research/ProximityGap/Frontier/FibreEdgeBound.lean).
For $L=15$ and $a\ge722335409$, (2) gives $s>3n/4$, so these
classes are unique whenever they exist.

## Counting several classes

Take $t$ distinct classes, each with $s\ge b$. Let $d_x$ count how
many of their shift sets contain $x$. The sum of $d_x$ is at least
$tb$ and the sum of $d_x(d_x-1)$ is at most $t(t-1)n/2$. Because
$d_x$ is integral, $(d_x-q)(d_x-q-1)\ge0$ for any natural $q$.
Summing gives
$$
          4qtb\le n\big(2q(q+1)+t(t-1)\big).                  \tag{3}
$$
For ten candidates at 722,350,000 hits, (2) gives $s\ge768786648$. Taking $q=11,t=16$
violates (3) by 59,920,896. The [integral count](../../../ArkLib/Research/ProximityGap/Frontier/FibrePackingIntegral.lean)
and [three sets of certificates](../../../ArkLib/Research/ProximityGap/Frontier/FibreClassCounts.lean)
check the tables over the natural numbers. The Lean inputs expose the
grid as an injection on a product of fibres, an injection of quotient
labels, and a permutation acting by multiplication by $\tau$. On a
coset these come from grouping equal $m$th powers and choosing one
representative per fibre. Applying this scalar estimate across many
classes or interleavings requires further work.
