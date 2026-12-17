# Five mixed relations are necessary at combined dimension 134

At $n=2^{30}$, $D=536870911$, $A=549453955$ and
$B=154095187621958656428822154526901524485$, suppose $M>B$ distinct
messages of degree at most $D$ agree with the same word at $A$ or more
sites each. Use a smooth multiplicative grid in characteristic zero or
$p>100n^2$, including the BLS scalar field. Mark $A$ hits per message.
Write $r,s$ for the affine dimensions of the messages and their monic
complementary locators, and assume $r+s=134$.

**Written result.** On the common parameter line described below, shorten
each system independently to dimension five by generic point conditions.
The product rank is **at most 20**. Hence proving a universal lower bound
of 21 in [#4783](https://github.com/SlopDotCash/proximityprize/issues/4783)
would already exclude this layer. The subsequent [mixed five-cut argument](mixed-five-cuts.md) and
[two-slot comparison](mixed-five-nonconcurrent.md) exclude the last
dimension-134 profiles for the specified BLS problem in writing. They
do not need a universal product-rank bound of 23. The unrestricted
first failure remains open.

The new observation is that a relation surviving two cuts on one side
forces a loss of at least three dimensions on the other. This connects
the two directions of contraction. It also identifies one-dimensional
kernels whose descent improves the pencil bounds.

## Independent cuts

Use [scalar packing and field rigidity](pp26-fieldrigidity.md) and
[common-agreement descent](common-agreement-quotient.md) as in
[short-pencil growth](short-pencil-growth.md). This allows any positive
finite interleaving width. Over extended constants the two birational
systems $U,V$ have dimensions $r,m=s+1=135-r$ and degrees
$d=r-1+k,c=s+w$. We have $55\le r\le79$, $k\ge7$, $w\ge13$ and
$k\ge8$ if $r\ge65$. The last statement follows from the
[first shift count](shift-growth-budget.md#1-one-quotient-word-and-the-first-count)
at $t=3$ since $\binom{147}s\le B\binom{s+3}3$ for $55\le s\le69$.
The newer [five-site result](five-site-omissions.md) gives $k+w\ge24$.
We do not need that extra inequality.

Let $U_i,V_j$ be the respective systems after imposing $r-i,m-j$
independent generic point conditions. Work before evaluation on the grid.
Write $R(i,j)=\dim U_i V_j$ and
$$
 K_{ij}=\{F\in U_i(X)\otimes V_j(Y): F(X,X)=0\},
 \qquad \kappa_{ij}=ij-R(i,j).
$$
All products and ranks use a common extension of the rational function
fields of the cut points. Extra independent parameters preserve ranks.

Suppose $\kappa_{i,b}>0$ for $b\le j$. Then
$$
                  \kappa_{ij}-\kappa_{i-1,j}\ge j-b+1.       \tag{1}
$$
Indeed take $q=j-b+1$ fresh locator points $y_1,\ldots,y_q$ and a
fresh message point $x$. For each $t$, choose a nonzero relation $F_t$
after imposing **all but** the $t$-th of these locator conditions.
Choose it over the field omitting $x,y_t$. This is possible by solving
the coefficient equations before extending scalars. It vanishes at
every $Y=y_u$ for $u\ne t$. Since $x,y_t$ are independent transcendentals
over its coefficient field, $F_t(x,y_t)\ne0$. Hence evaluation at $X=x$
has image dimension at least $q$ by the diagonal matrix of values at the
$y_u$. Its kernel is $K_{i-1,j}$ by exactness of tensoring over a field.
This proves (1). Interchanging the variables proves the other direction.

For example, if $\kappa_{55}=3$ and $\kappa_{53}>0$, (1) forces
$\kappa_{45}=0$. The lower ranks at different cuts cannot all be chosen
independently, even if separate concavity permits them.

## Recovering a pencil from two small kernels

We recall the [rank-one descent](pp26-curvature.md#3-rank-one-descent-and-the-sharp-concavity-profiles)
with general indices. If $\kappa_{ij}=1$ and $\kappa_{i+1,j}=2$,
some nonconstant rational function $z$ satisfies
$\dim(U+zU)-r\le i-1$. To see this, keep the locator cuts fixed and write
the relation in a basis of $V_j$. Its coordinates are polynomials in $X$.
On omitting any one message cut, evaluation of the two-dimensional
kernel at that omitted point has rank one. The point is transcendental
over the smaller field, so the two polynomial vectors there are
proportional over the rational function field in $X$, by vanishing
of every two-row minor. Thus the projective direction of the original
relation is independent of each individual message cut. Normalize by
a nonzero coordinate and intersect the fields omitting one variable at
a time. This removes all message cuts.

Clear denominators and divide out the common polynomial factor to get a
primitive vector $\phi$. The space of polynomials $a$ with every
$a\phi_l\in U$ has dimension at least $r-i+1$. Indeed the original
relation yields a nonzero such multiple after the $r-i$ conditions.
Primitivity makes the multiplier polynomial by Bézout, and each generic
condition on the vector is one condition on the multiplier. Each drops
dimension by one while that space is nonzero. Two entries of $\phi$
must be linearly independent over constants by the diagonal identity and
independence of the chosen basis of $V_j$. Their ratio supplies $z$,
since the two entries times that same multiplier space lie in $U$.
The argument with $V$ gives growth at most $j-1$ when
$\kappa_{ij}=1,\ \kappa_{i,j+1}=2$.

For these uses the growth is at most three. By the
[short-pencil theorem](short-pencil-growth.md) the degree of $z$ in the
common parameter must be at least four. That theorem allows extension
of constants, so the remaining cut parameters cause no specialization
problem. For a system of dimension $l$ with growth at most $b$, each
successive condition $z^j a$ in the system costs at most $b$ dimensions
among surviving starting points. Indeed the previous power already lies
in the system, and multiplication by $z$ modulo the system has rank at
most $b$. Hence a nonzero chain survives through power
$\lfloor(l-1)/b\rfloor$. Coprimality of numerator and denominator shows
the system degree is at least $4\lfloor(l-1)/b\rfloor$, by applying the
degree bound to both ends. In particular, for the message side $b\le3$
gives $d\ge r+9$ and for the locator side $b\le2$ gives $c\ge s+17$.

## Cases if the kernel has dimension at most four

Assume $\kappa_{55}\le4$. The two pencil increments $P,Q$ used below
can be any integers at most $k+1,w+1$ respectively, in the displayed
ranges. The default pair is $(8,14)$.

* If either $\kappa_{45}$ or $\kappa_{54}$ is zero, use the corresponding
  full rank. Otherwise (1) applied in both directions bounds each by two.
* If $\kappa_{53}>0$, then $\kappa_{45}\le1$ by (1), and
  $\kappa_{54}\ge\kappa_{53}+1$. Hence the latter two kernel dimensions
  at $(5,3),(5,4)$ are one and two. Locator descent gives $Q=18$.
  Use $P=9$ when $r\ge65$.
* If $\kappa_{35}>0$, the reversed argument gives $\kappa_{54}\le1$ and
  kernel dimensions one and two at $(3,5),(4,5)$. Message descent gives
  $P=11$.
* Otherwise both $(3,5)$ and $(5,3)$ have full rank. If $(4,4)$ also
  has full rank, use the three full ranks. If $\kappa_{44}>0$ then
  $1\le\kappa_{44}<\kappa_{54}\le2$. Message descent again gives $P=11$.

Every row of this table includes $R(5,5)\ge21$. The largest price in
each row occurs at $r=67$ except for the early range, where it is at 64.

| Additional rank floors | $P,Q$ | $r$ | Upper bound on $M$ |
|---|---|---|---:|
| $R(4,5)=20$ | 8,14 | 55–79 | 148553960746581790434896054897257670689 |
| $R(5,4)=20$ | 8,14 | 55–79 | 150903041991833899905110325143632971439 |
| $R(4,5)\ge19$ | 8,18 | 55–64 | 138309691761238369028126106771991244985 |
| $R(4,5)\ge19$ | 9,18 | 65–79 | 154014506059691404213426263423545417142 |
| $R(5,4)\ge19$ | 11,14 | 55–79 | 150546015545941183305758304293550248372 |
| $R(3,5)=R(5,3)=15,\ R(4,4)=16$ | 8,14 | 55–79 | 151803755956371289856044683940640794393 |
| $R(3,5)=R(5,3)=15$ | 11,14 | 55–79 | 150850779734947134344432911457696948936 |

## Pricing the profiles

On the actual $r$ by $m$ rectangle start with $L(i,j)=i+j-1$,
$L(2,j)=j+\min(j,P)$ and $L(i,2)=i+\min(i,Q)$. Include the seeds in
the table and raise to the least simultaneous floor using unit growth
and separate integral concavity. These rules follow from
[generic roots and independent point conditions](secant-rank.md#3-product-ranks-after-independent-point-conditions).
Each interior entry along an axis must be at least the ceiling of the
mean of its neighbors. Each update preserves $L\le R$.

For completeness, the [shared-word filtration](pp26-sandwich.md#keep-the-degree-through-both-contractions)
bounds $M$ by the sum in message degree $a$ of the dimensions of the
diagonal-vanishing tensors at $(r,m)$. Use upper bounds $v_0(i,j)=j$,
$v_1(i,j)=ij-L(i,j)$ and zero for $a\ge j$. At $i=2$ use
$v_a(2,j)=(j-aP)_+$ by the
[pencil multiplicity argument](pp26-bundles.md#applying-the-residual-root-lemma)
with $P$ independent residual roots. The replay verifies that the
degree-one row agrees with this boundary. Elsewhere use
$v_a(i,j)=v_a(i-1,j)+v_{a-1}(i,j-1)$ for $2\le a<j$. Summing these
**specified majorants** gives
$$
 F(2,j)=\sum_{a\ge0}(j-aP)_+,\quad F(i,1)=1,\qquad
 F(i,j)=F(i-1,j)+F(i,j-1)-L(i,j)+L(i-1,j)+1.
$$
The difference uses the exact degree-one majorants. Subtracting two
lower bounds for unknown actual ranks would be invalid.

Use mixed differences $\gamma_{ij}=L(i,j)+L(i-1,j-1)-L(i,j-1)-L(i-1,j)$
for $i,j\ge2$. As in the [path formula](short-pencil-growth.md#7-arithmetic-certificate),
Pascal summation starting from $F(1,j)=j$ would give
$$
 \binom{134}{r}-\sum_{i,j}\gamma_{ij}\binom{136-i-j}{r+1-i}.
$$
Indeed each mixed difference contributes once at each position in its
row at or to the right of its column, and summing paths from those
positions gives the indicated binomial. On row two this construction
has successive increments $1+(j-P)_+$ while the pencil gives
$1+\lfloor(j-1)/P\rfloor$. Correcting the increments and summing the
paths adds
$$
             -\binom{134-P}{r}+\sum_{a\ge1}\binom{133-aP}{r-1}.
$$
Here a term with upper index below the lower index is zero. Specifically
each extra unit at row two, column $j$, has weight
$\binom{r-2+m-j}{r-2}$. Write $(j-P)_+$ as a sum of unit steps
starting at columns $P+1,P+2,\ldots$ and the floor as unit steps at
$aP+1$. Two applications of the hockey-stick identity give the correction.
At most nine terms survive since $P\ge8$ and $m\le80$.

## Reproduction and scope

The [probe](../../../scripts/probes/probe_mixed_cut_rank.py) computes every
rectangle, checks the signed supports against the Lean definitions, and
compares degree vectors, scalar totals and binomial prices. Using the
original $P=8,Q=12$ with only the single seed reproduces the peaks
175369318505947579922841130463055561367 for 22 and
129189667602752608204275745688943347416 for 23, both at $r=67$.
No second conjectural seed is needed once (1) and the newer pencil
bounds are used.

As a control, take the unmarked spaces
$\langle 1,X^{b+1},\ldots,X^{l+b-1}\rangle$ with $(l,b)=(67,8),(68,16)$.
After shortening to five and removing the cut vanisher, each contains
$X^{b+1}P_3$, with $P_3$ the cubic polynomials of degree at most three.
Sixteen products therefore span only seven dimensions, giving rank at
most 16 even for generic cuts. The probe gets 16 over $\mathbb F_{65537}$.
Replacing the missing coefficients by equality at $b$ disjoint pairs
$(2i,2i+1)$ as in the [nodal model](pp26-castelnuovo.md#4-a-sharp-nodal-countermodel-including-every-higher-order)
gives 25 at the same cuts. These finite checks use consecutive points
starting at 100 and 200. Neither constructs a marked list.

[MixedCutRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/MixedCutRank.lean)
proves the dimension loss given diagonal evaluations, certifies all 150
prices, and derives five relations under the stated cut, degree and
contraction inputs. The geometric realization of the evaluations,
descent, rank propagation and population comparison are written proofs.

~~~sh
python3 scripts/probes/probe_mixed_cut_rank.py
python3 scripts/tests/test_mixed_cut_rank.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MixedCutRank.lean
~~~
