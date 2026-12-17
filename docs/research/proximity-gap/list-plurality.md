# From complete fibres to weighted predictions

## What survives a partial fibre?

A message can miss a site on every good fibre. To count such
messages in a common scalar family, count all the hits together.
At a site where the common multiplier is nonzero, the received word
can serve at most as many messages as the most frequent scalar
prediction on that fibre. This observation loses the identity of
each message's 33 good labels. To compensate, give a message with
34 scalar agreements twice the weight of one with 33, and so on.

Use the [eighth-rate parameters](list-pole-components.md#1-consequences-for-list-decoding)
$h=2^{22}$, $B=154095187621958656428822154526901524485$, over
primes at least the BLS scalar prime with $256\mid p-1$ for the
scalar results and $256h\mid p-1$ for the physical ones. Normalize
a physical coset to the group. Write
$$
    v_*(y)=P(y)+\lambda(y^{32}-c/y),\qquad
    \deg P\le31,\quad \lambda\ne0,\quad c\in\mu_{256}.
$$

## 1. A weighted scalar theorem

On $m$ of the 256 labels let $v$ differ from $v_*$ in at most
$d$ entries. Give a family of distinct scalar polynomials $g$ of
degree below 32 a common palette of at most $2^{30}$ label-value
pairs. Require that whenever $g$ has 33 agreements with $v_*$ on
the unchanged labels, it makes a palette prediction outside those
33 labels. This holds if every member predicts in the palette at
one external label, or if every member predicts in it at 34 or
more distinct labels. Write $J_g$ for the number of hits on $v$.

The following strict upper bounds hold for
$\sum_g(J_g-32)_+$ as fractions of $B$.

| $m$ | Maximum $d$ | Upper bound |
|---:|---:|---:|
| 254 | 20 | 0.931 |
| 255 | 19 | 0.890 |
| 256 | 18 | 0.844 |
| 256 | 19 | 0.997 |

In particular the [scalar palette question](list-structure.md#5-the-remaining-mathematical-question)
requires at least **21 changes** from every $v_*$ in any list of
size at least $B$. Arbitrary scalar words remain open.

**Clean case.** The number $c_g$ of unchanged agreements is at
most 33 by clearing the simple pole. At equality the numerator
of $v_*-g$ is $\lambda L_T$ with $T$ the 33 clean hits, and
$\prod T=c$. An external prediction fixes the nonzero locator
value at that site. One unit of weight is therefore paid by
$2^{30}U(33,1)$ using the [compressed chord bound](list-compressed-chords.md).
Each additional agreement on a changed label is another such
prediction at a known site and costs at most $U(33,1)$ per site
across the entire family. The clean charge is at most
$(2^{30}+d)U(33,1)$.

**Other cases.** If $c_g\le32$ put $j=33-c_g$. Let $e$ be the
number of changed hits. Choose all clean hits and any $j$ of the
$e$ changed hits. There are at least $(J_g-32)_+$ choices, since
$\binom ej\ge e-j+1$ for $1\le j\le e$ by fixing $j-1$ elements.
For each fixed set $D$ of $j$ changed labels a given message
contributes at most once. Within this class different selectors
meet in at most 31 labels, by interpolation. All counts below
use this restriction **only within the same class**. Applying
it across different choices of $D$ would incorrectly exclude
repeated selectors for a single message.

## 2. The charge for one class

Put $n=m-d$ using the actual number of changes. At $j=1$ the
[one-change argument](list-two-defects.md) uses at most
$256U(32,1)$ per class. At $j\ge6$ delete a clean label, giving
the bound $\binom n{32-j}/(33-j)$ per class in the ranges used.

For $2\le j\le5$ remove a clean pair. Use the equations and
notation of the [component proof](list-pole-components.md).
There are $k=31-j$ clean labels left. From $t$ disjoint completing
pairs count ordered independent tuples of size $j$. The following
lower bounds apply.

* At $j=2$ omit pair deletions of product equal to the product of
  the two defects. At least 450 deletions per row remain, and
  [at most two pairs per slope](list-two-defects.md#3-two-defects-give-a-family-of-lines)
  give $R_2(t)=t(t-2)_+$.
* At $j=3,4,5$ use $R_j(t)=t(t-1)(t-b_j)_+^{j-2}$ where
  $b_j=(j-1)(j+2)/2$. The first two directions are independent.
  At each remaining step a hyperplane contains the span so far.
  For $j=3,5$ the pole count is prime, so every hyperplane
  contains at most $b_j$ pairs by the [common factor argument](list-pole-components.md#one-factor-accounts-for-the-whole-kernel).
  At $j=4$ apply this only on irreducible cores and separately
  add $114E(n)/406$ per class from equation (4) there, using
  $U(27,1)$ in place of the older single-query bound.

Fix the core product and an ordered independent tuple. The
equations recover **all** $j$ locator evaluations on $D$.
For a pivot $a\in D$ put $s=|D\cup(a^2/D)|$. Thus the sum of
the independent tuple counts over ordinary cores is at most
$$
         Z=256\,U(k,s)\prod_{i=0}^{j-1}\binom{n-2i}2 .
$$
If $qt\le r+R_j(t)$ for integers $0\le t\le114$ with $q>0,r\ge0$,
the ordinary contribution per class is at most
$$
       \frac{r\binom nk+Z}{q\,h_j},\qquad
       h_2=450,\qquad h_j=\binom{k+2}2\quad(j\ge3).
$$
The range is sufficient because the 31 retained sites exclude
31 of the 256 labels. The verifier chooses a secant through two
consecutive integers and checks it on the entire range. After
adding the exceptional charge one may always take the smaller
of this bound and the single clean deletion bound.

Average over the $j$ pivots in each $D$ before summing over $D$.
For a fixed pivot, among the other $d-1$ changed labels there
are $f\in\{0,1\}$ fixed points of the reflection, $p$ complete
two-element orbits and $l=d-1-f-2p$ singletons. Selecting $i$
fixed points, $u$ complete orbits and one member each from
$w$ other orbits gives $s=2j-1-i-2u$ and multiplicity
$$
        \binom fi\binom pu\binom{p-u}w2^w
                      \binom l{j-1-i-2u-w}.
$$
Maximize the sum over $f,p$ and multiply by $d/j$. This proves
the weighted table by the [exact replay](../../../scripts/probes/probe_list_plurality.py).

## 3. Two physical consequences

**Arbitrary physical words with a common auxiliary word.** In the
[physical selector theorem](list-pole-components.md#1-consequences-for-list-decoding)
allow up to 18 changed labels on all 256 sites. The list has size
below $0.969B$. Use one selector per message. The same class
charges apply to the changed rows since agreement with $W_0$ on
32 whole fibres determines the physical message. For the clean
rows use the [coupled count](list-coupled-directions.md#6-combine-the-charges)
and the [one-large-region argument](list-auxiliary-product.md).
In the justification of the extension of the coupled count in
[§7](list-pole-components.md#7-prices-on-the-remaining-set-of-labels),
$n$ now runs from 238 to 256, so $205\le n-33\le223$.
The same upper bounds and positivity checks hold. The large
region costs at most $2^{30}U(33,1)$. The verifier allows the
slightly larger clean charge from §1. At 19 changes the calculated
bound exceeds $B$.

**Common multiplier without complete fibres.** Suppose every
physical message has the form
$$
       F_g(X)=F_0(X)+C(X)g(X^h),\qquad 0\ne C,\quad\deg C<h
$$
with vector coefficients of arbitrary positive width, and has
at least $34h$ hits against the same arbitrary received word.
Write $L$ for the list size. At most $h-1$ sites are zeros of
$C$. At every remaining site $x$ the received value determines
at most one possible $g(x^h)$. These predictions give a palette
of size at most $256h$. Each message has at least $33h+1$ hits
on nonzero sites and thus predicts in the palette on at least
34 labels.

Let $M_y$ be the largest number of messages making one prediction
at $y$ and $a$ a minimizer. Choose a most frequent prediction on
each label other than $a$. Counting all physical hits gives
$$
     34hL\le h\sum_y M_y+(h-1)(L-M_a),
     \qquad h\sum_{y\ne a} M_y\ge33hL+L-M_a .
$$
Therefore $\sum_g J_g\ge33L$ on the resulting 255-label word.
If $L\ge B$ this word must differ from every $v_*$ in at least
20 entries. In fact, let $R_y$ be the number of messages predicting
$v_*(y)$. For every choice $T$ of at most 19 of the 255 labels,
$$
       \sum_{y\notin T\cup\{a\}}(M_y-R_y)>L-0.890B.
$$
Indeed use the plurality on $T$ and the reference elsewhere in
the weighted theorem. At 254 labels the analogous argument for
an arbitrary scalar list with 33 hits each and a prediction at
one missing label gives a deficit exceeding $L-0.931B$ after
removing any 20 labels.

There is also a consequence directly on the received symbols.
Allow 19 arbitrary fibres and count $r$ sites with $C(x)\ne0$
outside them where the word differs from $F_0(x)+C(x)v_*(x^h)$.
Use the plurality on the free fibres and $v_*$ elsewhere.
The full 256-label weighted bound gives some $Q<0.997B$ with
$$
       34hL\le h(32L+Q)+(h-1+r)L .
$$
Thus $L\ge B$ forces $r>1+0.003h$, at least **12584 sites**.
The [physical descent theorem](list-physical-descent.md) supplies
the common multiplier for a putative overflow of rational rank
at most two over the field of $X^{2h}$. No such reduction is
known here in arbitrary rank.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListPlurality.lean)
checks the weight, deficit, deletion of a least frequent label and
physical residual inequalities. The replay also includes an example
over the field of order 193 with two messages and no complete
fibres. The geometric and counting arguments are written, and
the unrestricted prize theorem remains open.
