# Quartic products after surplus-three descent

Use the [smooth half-rate predecessor](dense-grid-fibres.md#3-a-bound-for-every-marking-at-the-half-rate-predecessor)
at $n=2^{30}$, $D=536870911$, $A=549453955$ and
$B=154095187621958656428822154526901524485$. The characteristic is zero
or $p>n(n+1)$. For an over-budget list of $M>B$ distinct messages at
any positive finite width mark $A$ hits per message. Suppose the affine
dimensions of messages and monic complementary locators satisfy $r+s=134$.

**Theorem.** The normalized locator series $V$ of degree $c$ satisfies
$$
            \dim(VP_4)\ge s+16,\qquad c\ge s+11.
$$
Here $P_i$ denotes the polynomials of degree at most $i$. The union of
the roots of all normalized locators contains at least **152** distinct
points. These conclusions hold at every marking in the stated dimension
case. They do not decide the unrestricted list threshold.

## 1. Contract a point before counting independent triples

By [field rigidity](pp26-fieldrigidity.md) and
[the dense-fibre bound](dense-grid-fibres.md#4-combined-dimension-134)
we have $55\le r,s\le79$ and a common parameter. The packed, translated
messages span a space $U\subset P_d$ of dimension $r$, with $d\ge r+4$.
There are at least $d+c+3$ active parameter values. Retain exactly
$d+c+3$. Each label has a set $Q_i$ of $d+3$ hits where its original
normalized locator $L_i$ is nonzero. Choose any such set. All hits here
are with one quotient word.

On $Q_i$ take a matrix $D_i$ whose rows span the orthogonal complement
of the evaluations of $U$. For $S\subseteq Q_i$ and $T=Q_i\setminus S$
put
$$
 W(T)=P_d(-T),\quad k_T=\dim(U\cap W(T)),\quad
 b_T=\dim((W(T)+U)/U).
$$
A dependency on the columns in $S$ is an evaluation vector supported on
$S$. Hence
$$
 k_T=|S|-\operatorname{rank}D_i[S],\qquad
 b_T=\operatorname{rank}D_i[S]-2\quad (|S|\ge2).
$$
In the second equality use $\dim W(T)=|S|-2$. In particular every pair
of columns is independent.

Fix $r$ positions giving an evaluation basis of $U$ on $Q_i$. Suppose
every subset of those $r$ columns of rank at most three has size at
most $H$, where $3\le H<r$. Contract any first column. The other
$r-1$ columns give nonzero vectors whose two largest parallel classes
have sizes summing to at most $H-1$, since two classes together with
the contracted column have rank at most three. There must be at least
two classes since $H<r$.

Put $n_0=r-1$, $u=H-1$. The sum of the squares of the class sizes is
at most
$$
       L=\max\{\lfloor n_0 u/2\rfloor,(u-1)^2+n_0-u+1\}.
$$
Indeed if the largest class has size $x\le u/2$, bound each square by
$u/2$ times the size. Otherwise bound the sum by
$x^2+(n_0-x)(u-x)$ and use convexity on $[u/2,u-1]$. Thus there
are at least $P=r(n_0^2-L)$ ordered independent triples, each with
at least $r-H$ extensions to an independent quadruple. Counting the
smaller subsets as well gives at least
$$
 J(r,H)=1+r+\binom r2+\lfloor P/6\rfloor
                      +\lfloor P(r-H)/24\rfloor               \tag{1}
$$
independent subsets of size at most four.

Each such subset can be omitted while preserving evaluation rank.
Extend the surviving basis positions to a basis avoiding those omitted
positions. The resulting degree-$r$ coordinate products on $VP_4$
vanish on every other label's multiplier space $L_j P_4$, since a
basis detects the nonzero difference of messages. On $L_i P_4$ they
are independent by [triangular evaluation](cubic-locator-quotient.md#2-a-family-of-products-distinguished-by-omitted-positions),
using the vanisher of each omitted set as its test multiplier. The
vanisher is allowed since it has degree at most four. This works even
when some roots of $L_i$ lie outside the retained sites.

## 2. The exceptional population

We spell out the changes to [the common-union argument](cubic-locator-quotient.md#3-the-large-sets-of-rank-at-most-two).
Consider the sets $T\subseteq Q_i$ for any $i$ with $b_T\le1$.
If the maximum $k_T$ is at most $2r/3$ (or the family is empty),
let $a=\lfloor r/3\rfloor$ and take the exceptional population empty.
Otherwise write the maximum as $r-a$ and call $T$ large if $b_T\le1$
and $2k_T>r+a$. Set aside every label whose $Q_i$ contains a large
set. In both cases $3a\le r$, and the remaining labels satisfy the
rank-three hypothesis with
$$
                    H=\lfloor(r+a)/2\rfloor+3 .
$$
Indeed $|S|\le k_T+3$ for rank at most three, and when $|S|\ge2$
the complementary set has $b_T\le1$.

The exceptional labels are covered by at most $a+1$ families, each
having all its differences in a fixed polynomial multiple of $P_{r-a}$.
For clarity, shrink large sets to minimal ones, retaining a maximizer
$T_0$. Each gives $W(T)$ of dimension $k_T+b_T\le r-a+1$.
For two distinct minimal sets the $U$-intersections have nonzero
intersection, so $W(T)+W(T')=W(T\cap T')$. Minimality forces their
images modulo $U$ to be distinct lines and $W(T\cup T')\subseteq U$.
The intersections in $U$ for $T_0$ and two others meet nontrivially by
the strict sum $k_0+k_T+k_{T'}>2r$. Applying the same sum formula to
each pairwise union and the third set forces that union to contain the
third set. Hence all pairwise unions equal one set $C$.

For two or more minimal sets, subtract a common interpolant on $C$ in
the message translate, obtained by splitting the difference of two
labels in $W(T)+W(T')$. The distinct quotient lines force both parts
into $U$. On $C$ the residual evaluations for the different minimal
sets are supported on disjoint sets $C\setminus T$. The dimensions of
these supported spaces are $k_T-\dim W(C)$. In dimension
$r-\dim W(C)$ the maximizing one leaves room for at most $a$ other
positive dimensions. Zero residuals hit all of $C$ and can be included
in the maximizing family. For a single minimal set the family bound
holds directly.

In each family apply [subspace separation](shared-locator-rank.md#restriction-to-whole-subspaces)
to the original locator lines and the error rows multiplied by $P_2$.
A difference has at least three nonzeros on another label's $d+3$
positions. The multiplied rows lie in dimension at most
$(r-a+3)+3$, counting the multiplied differences and one reference row
with its multiples. A singleton satisfies the same size estimate
directly. Consequently the exceptional and remaining counts satisfy
$$
 M_{\rm exc}\binom{s+2}2\le(a+1)\binom{139-a}s,\qquad
 M_{\rm rem}J(r,H)\le\binom{r+\dim(VP_4)-1}r .                 \tag{2}
$$

If $\dim(VP_4)\le s+15$, the latter numerator is at most $\binom{148}r$.
The maximum integer sum in (2) over all 575 cells is
$$
             111272423642586774338761202641688198674<B
$$
at $(r,a)=(72,24)$. This proves the dimension claim. Since $VP_4$
lies in $P_{c+4}$, we have $c\ge s+11$, and the palette contains
at least $(r+4)+(s+11)+3=152$ points.

## Verification

[QuarticLocatorDescent.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarticLocatorDescent.lean)
checks the uniform implication from (2) and the palette arithmetic.
The contraction and geometric application are written. The
[exact verifier](../../../scripts/probes/probe_quartic_locator_descent.py)
also checks 23,112 extreme parallel-class configurations and every one
of the 31,232 spanning subsets of the simple binary rank-four geometry.

~~~sh
python3 -B scripts/probes/probe_quartic_locator_descent.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarticLocatorDescent.lean
~~~
