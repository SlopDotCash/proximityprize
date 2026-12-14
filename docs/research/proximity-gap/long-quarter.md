# High contact and long monomials at quarter rate

Take $n=2^{30}$ and $k=2^{28}$. On every injective grid over a
prime field $p\ge P_{\rm BLS}$ and at every positive width, at most
$\lfloor p/2^{128}\rfloor$ messages agree with a fixed centre on at
least **474,343,371** sites. This proves safety through **599,398,453**
errors and first failure at least **599,398,454**, a gain of 755
over [the four-cap calculation](graph-quarter.md). The proof is
written with exact arithmetic certificates. The crossing is still open.

## Why choose a coefficient before choosing a word?

A regular solution of a differential equation with almost maximal
contact uses nearly all the available zeros of its last derivative.
At a site where many solutions agree, high contact is useful for
constructing a second equation. It is also costly for the coefficients
of the first equation. To use that cost one needs a single coefficient
that works for the entire collection of words. A direct choice by
maximum weight alone leaves too much scope for cancellation.

Here the graded degree divides the problem. A large grade makes the
ordinary quotient small enough. A smaller grade limits the ordinate
degree of a long monomial much more sharply than total degree does.
We test linear combinations in a fixed order. When a combination
vanishes identically, that identity eliminates some possible local
cancellations at every site. If a combination survives, its Newton
polygon measures how much contact can still be present. This either
concentrates the agreement probabilities or bounds the number of
words directly. In the former case, order four permits a much smaller
concentration requirement than the order-three estimate.

## The weight-eleven product

Use the [previous schedule](graph-quarter.md#quotient-tests) with
$A=474343371$, $D=k-1$, $\gamma=A-D+4$. Keep the primary support,
Early, Middle, the fifteen ordinary Late tests and all three Final
tests. The new minimum margins through the ordinary Late tests are
$3331560304303575593894$, $4444381762363242569$,
$173614395182858901524279$ and
$4671169580242887758529800231813480889474155160$ respectively.

The only remaining product dominating $(23,11,2)$ has exactly these
total, weight and last degrees. If it splits, stop and count its two
last-linear factors separately, as below. Otherwise call this primitive
irreducible equation $G$. Put $\mu=\deg_{t+4x}G$, with $t$ the total
jet degree and $x$ the degree in positive slots. Set
$e=\Delta+11-23D\ge0$, where $\Delta$ uses weights one on $X$ and
$D-i$ on $Y_i$. Use the [ordinary comparison](shifted-quarter.md#deletion-before-the-quadratic)
with support
$$
       (m,W,v,c,C)=(24000000,23457299,42409669,3915180,115100000).
$$

* For $\mu\ge50$ take graded reduction 50 and slope $23/30$.
  The margin is $84760878728231972276220859420630662278538$.
  At $A-1$ this becomes $-310761774339407698393625382372360055138408$.
* For $e\ge33000000$ take reduction 23 and slope $8/9$, since
  $8D\le9(\gamma+33000000)$. Indeed the loss per monomial stays
  at most $\gamma$, but the total degree cutoff decreases by at
  least $23D+\gamma+33000000$ per step after including the weight
  discount. The margin is $1400787783159025715046099110859071185086739018$.

Suppose now $\mu\le49$ and $e\le33000000$. Put $U=405000$.
Call a regular word tight if some set $I_f$ of $A$ hits has
$$
                   \sum_{a\in I_f}g_a\ge\Delta+\gamma-U,        \tag{1}
$$
where $g_a$ is forward contact. Fix one such set for each tight
word. The uniform comparison of [graded hit orders](graded-hit-orders.md)
covers the other regular words.

## Tight words

A positive-slot monomial of weight eleven and length $r$ has
$3\le r\le9$. Its coefficient in $X,Y_0$ has ordinate degree at most
$\min(23-r,49-5r)$. There are three alternatives.

1. If length three occurs, its monomial must be $Y_3Y_4^2$.
   The [cubic estimate](cubic-hit-moment.md#statement) with allowance
   14000000 includes every word satisfying (1). Its regular ceiling
   including exclusions is $472656452077039135582933776728084$.
   Set these words aside.
2. If all lengths lie in $[4,7]$, use [the Newton estimate](newton-quarter.md).
3. Otherwise the minimum length is at least four and the maximum
   length is eight or nine. Use the extension below.

In the latter two cases, after excluding at most nineteen polynomial
roots, every distribution on tight words has hit marginals satisfying
$\sum_a p_a^2>0.1953n$. Thus [the weighted comparison](graded-hit-orders.md#conditional-population-result)
applies on this sublist. Both auxiliaries are proper on the same
irreducible $G$, so their product is proper there. When only the
uniform comparison is needed we use that auxiliary alone. If there
are no remaining regular words the constant one suffices.

### An extension through length nine

Use the notation and proof of [the projection argument](newton-quarter.md#choosing-a-projection-before-counting-words).
Order positive-slot exponents lexicographically. At length nine the
vectors are $(7,2,0,0),(8,0,1,0)$, at length eight they are
$(5,3,0,0),(6,1,1,0),(7,0,0,1)$. Take the first nonzero projection
in the following order. The table $L$ extends by zeros.

| Length | Projections | $L$ | Partitions | Least margin rounded down |
|---:|---|---|---:|---:|
| 9 | Sum | 9,5,1,1,1 | 12 | 5404058 |
| 9 | All coordinates | 9,5,2,2 | 12 | 136593846 |
| 8 | Sum | 8,4,2,1,1,1 | 97 | 80573586 |
| 8 | First coordinate | 8,4,3,1 | 97 | 9818826 |
| 8 | All coordinates | 8,4,2,1,1 | 97 | 9818831 |

For every nonzero translated term $T^b V^j$ of the chosen projection,
the same row reduction now allowing lengths four through nine gives
$g_a\le r+b+j-L(b)$. To check each nonzero entry $L(b)$, allow
only input weights above $11-L(b)$ in the partial-sum variables,
impose zero on output weights below $11-b$, on forbidden top lengths
and on earlier projections, and reduce the tested row. All five
families reduce to zero. In particular the last row uses both
length-eight identities. Dropping those identities would allow a
different local degree bound.

The remaining calculation is identical to the [Newton calculation](newton-quarter.md#factoring-one-coefficient).
The height allowance is still $(23-r)D+e$, even when the ordinate
degree is smaller than $23-r$. Check all partitions of every ordinate
degree through four or nine respectively, including the empty one.
The [integer certificates](../../../scripts/probes/fourth_order_lists/long_quarter.json)
give the displayed margins using the same scale $10^8$.

## Total charges and replay

The two proper auxiliaries together have total cap at most $1784367$
and weight cap at most $987073$. These fit the previous Late caps
$(42410400,23457299)$, as does the ordinary support above. The
[aggregate accounting](tilted-quarter.md#accounting-for-all-trajectories)
therefore applies unchanged. If this product is removed the last
degree drops, so there can be at most one weight-eleven special
charge. The reserve $10^{34}+13+8+14$ covers either the cubic
population or nineteen exclusions as well as the other exclusions.

Across the 600 ordinary terminal triples, the 84,660 cofactor checks
and the recomputed charges give a maximum ceiling of
$152960487849067196277585359627364493283$ at $(16,12,2)$, leaving
$1134699772891460151236794899537031202$ below the minimum budget.
The alternative [retained split](graph-quarter.md#population)
including the earlier charges has ceiling
$10201197835657053769402155228042178892$. Here no special deletion
can have preceded retention, since each would lower last degree.

Run the [combined verifier](../../../scripts/probes/fourth_order_lists/long_quarter.py)
with assertions enabled. It includes the three supporting replays.

~~~sh
python3 -B scripts/probes/fourth_order_lists/long_quarter.py
~~~
