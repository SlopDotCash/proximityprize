# Put the product in one more coordinate

## Why an artificial word helps

The [six-label argument](list-six-chords.md) forces conflicting
predictions when we have a whole family of selectors to choose
from. A hypothetical large list need only supply a fraction of
that family. Its members could avoid all the particular checks
used there. How can we exploit the same structure without assuming
that even one specified check occurs?

A common product gives us a second received word for free. It
has one coordinate, on which every selector of that product
interpolates. Put it next to the actual word. On a large region
where the paired word reduces to one scalar parameter, this extra
coordinate tells us exactly which parameter it is. Even better,
two different descriptions on large regions are now impossible.
Viewed in the extra coordinate, the received word cannot have
34 hits with any degree-31 polynomial. This tiny restriction
is what prevents two regions from coexisting.

The construction uses the [earlier idea of simultaneous
presentations](list-local-heights.md) in a specific way. We give
the same selector two explanations, one supplied by the problem
and one chosen to have a hard limit on its number of hits. The
argument below is finite and uses no conjectural transfer from
characteristic zero. I make no claim of historical priority.

## 1. A physical list bound

Normalize a smooth coset to $\mu_{256h}$ with $h=2^{22}$.
Take any prime at least the BLS scalar prime with $256h\mid p-1$,
any positive interleaving width and degree below $32h$.
Write $Y=X^h$ and put $B=154095187621958656428822154526901524485$,
the minimum list budget. Fix two **arbitrary** words $W_0,W$.
Fix a product $c\in\mu_{256}$ and a set $S$ of $m$ data labels.
Count distinct messages that satisfy both requirements.

* On $W_0$ the message has 33 whole fibres with labels $T\subset S$
  and $\prod T=c$. The message may choose its own $T$.
* On $W$ the message has at least $34h$ hits anywhere.

The following are strict upper bounds as fractions of $B$.

| Data labels $m$ | Arbitrary $W_0,W$ | $W_0=W$ |
|---|---:|---:|
| 254 | 0.761037 | 0.749593 |
| 255 | 0.866356 | 0.854912 |
| 256 | **0.986748** | **0.975304** |

There is no hypothesis about a pole, shared hits, a common
multiplier, an antipodal restriction, or the locations of the
remaining hits. The fixed product is a genuine restriction. For
the [one-site extension](list-separated-marks.md), the argument
gives the sharper bound **$0.741963B$** on any realizable subfamily.

A version allowing sets of accepted symbols at the physical sites
also holds. At $m=256$, permit at most **1816858737** accepted
symbols summed over all $2^{30}$ sites, with a hit at a site if the
message value belongs to its set. The number of messages still
lies strictly below $B$. This replaces only the second requirement.

## 2. Which two words to compare

It suffices to prove the bounds for a list of size at most $B$.
If $B$ members were possible we could retain just those $B$.
Choose one $T$ per member. A fixed $T$ occurs at most once, since
$33h$ prescribed evaluations determine a message. Conversely a
33-set with product $c$ determines its own scalar message on
$$
 v(y)=y^{32}-c/y,\qquad
 g_T(y)=(y^{33}-c-L_T(y))/y,\qquad
 L_T(y)=\prod_{a\in T}(y-a).
$$
The leading and constant terms cancel, so $\deg g_T\le31$.
Its hit set on $v$ is exactly $T$. No degree-31 polynomial has
more than 33 hits on $v$, since after multiplication by $y$ the
difference has leading term $y^{33}$.

Interpolate $W_0$ separately on each fibre as a vector polynomial
in $X$ of degree below $h$. Denote the resulting word by $w_0$
on $S$, with alphabet $V$. Group the physical message coefficients
into consecutive blocks of length $h$ to get $P_T\in V[Y]$ of
degree at most 31. We apply the
[coupled direction count](list-coupled-directions.md#6-combine-the-charges)
to
$$
              (v,w_0)\quad\text{and}\quad (g_T,P_T).
$$
Every paired message has exactly 33 hits, even if the physical
message had additional whole fibres on $W_0$.

Here is precisely the input from that count. A patch consists of
a family of vector polynomials $Q+Dq$ with a fixed vector polynomial
$Q$ of degree at most 31, a fixed nonzero constant direction $D$
and scalar polynomials $q$ of degree at most 31. Its support is
the set of labels where the received word belongs to the affine
line $Q(y)+\langle D\rangle$. Use patches arising from a message
and one of its nonzero error directions. Equation (7) of the
linked proof bounds the number of messages belonging to **no**
patch of support at least 153 by strictly less than $C_m B$, where
$$
       (C_{254},C_{255},C_{256})=(0.741888,0.847207,0.967599).
$$
It applies to any collection of at most $B$ messages. We only need
the count through that equation, before the subsequent case split
about polynomials with many hits.

## 3. There is room for only one large patch

Project a large patch onto the auxiliary coordinate. Its direction
has nonzero projection, or else $v$ would agree with a polynomial
of degree at most 31 on the whole support. Thus we may normalize
this projection to 1. Subtract a multiple of the direction from
the polynomial part to make its first component zero. The whole
description now reads
$$
      w_0(y)=G(y)+D v(y)\quad(y\in A),\qquad
      P_T=G+Dg_T\quad\text{for messages in this patch},       \tag{1}
$$
where $A$ is the support, $D\in V$ and $\deg_Y G\le31$.
Indeed the auxiliary component of a paired message is $g_T$
as a polynomial, so it fixes the parameter everywhere.
Every hit of the paired message lies in $A$.

Two such supports overlap on at least $306-m\ge50$ labels.
Multiplying the difference of their two formulas by $y$ gives
a vector polynomial of degree at most 33 vanishing throughout
the overlap. It vanishes identically. The leading term determines
$D$, then the other coefficients determine $G$. Thus there is
at most one large patch. If $D=0$ it contains at most one
physical message. That case fits all the upper bounds below.

## 4. One physical hit suffices

Translate (1) back to the physical variable. The messages in
the large patch have the form
$$
                 G_*(X)+D(X)g_T(X^h),\qquad \deg D<h.
$$
When $D$ is a nonzero vector polynomial it vanishes at at most
$h-1$ sites by looking at any nonzero component. Each message
has at least one hit against $W$ off the selected $33h$ sites
and off these zeros. At such a site $x$, put $y=x^h$.
The received value determines $g_T(y)$ and therefore the nonzero
value of $L_T(y)$. Dividing all labels by $y$ changes the product
and locator value by the known factor $y^{-33}$. Hence the
[uniform anchor theorem](list-uniform-anchor.md#theorem) gives
at most
$$
                    U=2748060743418748785683452687
$$
possibilities for $T$ per site and accepted value. Neither the
site nor the value has to be chosen in advance. The total charge
for the large patch is at most $256hU$. For accepted sets the
charge is $U$ times the sum of their sizes.

When $W=W_0$, every label in $A\setminus T$ has nonzero scalar
residual $v(y)-g_T(y)$. Equation (1) shows that no site there
with $D(x)\ne0$ can be a hit. Thus only $256-|A|\le103$
fibres need be counted, at cost $103hU$. For the extension with
one prescribed query fibre, one should be careful. The last site
could be a zero of $D$. But the $h-1$ common hits together with
the query site force at least one nonzero site among them. If
the whole patch has the same $g_T(1)$ its size is at most $U$.
Otherwise two different values force $D$ to vanish on the $h-1$
common sites. The query site is then nonzero. This gives $hU$
in either case.

Adding these charges to $C_m B$ proves the table and the
one-fibre bound. The accepted-set claim uses
$$
           1816858737 U\le (1-0.967599) B.
$$

## 5. A description that does not mention products

Suppose the selected 33-sets have a common auxiliary rational
word $A/D$ on $S$, in relatively prime homogeneous forms of
degrees 33 and 2 respectively, with no denominator zero on $S$.
Assume it interpolates in degree at most 31 on every selected set.
Each set has a different auxiliary message because a message can
have at most 33 hits. When $D$ is proportional to $YZ$ in homogeneous
coordinates, comparison of the leading and constant terms of
$A-Dg_T$ fixes the product. This is exactly the case above.

For all other quadratic denominators the
[small pole argument](list-reciprocal-matching.md#5-the-small-pole-divisors)
applies on the full 256 labels. For completeness, any 31-set with
four or more extensions gives a pencil of disjoint quadratic
locators containing $D$. Subtract the two residual factorizations
after cancelling the common locator to see this. By the
[pair classification](list-fibre-directions.md#two-finite-consequences)
the pairs are all antipodal or all have one product. At most one
product pencil can contain $D$, since two such pencils intersect
only in the direction $YZ$. A selector has at most 16 antipodal
pairs and at most 16 pairs of that one product. Hence at least
496 of its 528 deletions lead to 31-sets with at most three
extensions. Double counting gives at most
$3\binom{256}{31}/496<0.325143B$ selectors. This step uses
only the first requirement.

Consequently an overflow consisting entirely of messages with
33 complete fibres cannot have such an auxiliary word on its
selectors. In particular, any construction of that kind must
escape the full family of quadratic denominators. Dispersed lists
and unrestricted families with varying products are still open.
One way to let the product vary is to [change a few entries of the
auxiliary word](list-two-defects.md). This preserves the exclusion
with up to five arbitrary changes. The [projective calculation](list-three-defects.md)
extends it to eight.

## Verification

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListAuxiliaryProduct.lean)
proves the coordinate change, the site comparison, the overlap
bound, the existence and count of charged sites, and the final
two-word inequality from numerical hypotheses. The application
of the patch argument and the two imported estimates are written
proofs. The [arithmetic replay](../../../scripts/probes/probe_list_auxiliary_product.py)
recomputes the inputs to the table and all the final comparisons.
No unrestricted list bound is formalized by these lemmas.
