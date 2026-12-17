# When two physical directions must be one scalar direction

## An inverse theorem at eighth rate

The familiar construction first groups sites by $X^h$, chooses a
scalar polynomial on the labels, and multiplies it by a common
polynomial of degree below $h$. What if the list uses the coarser
partition by $X^{2h}$, and has **two** free directions over its
function field? It could carry information inside every coarse
fibre, with the good sites varying from message to message. There
is no initial reason to expect either a monomial direction or a
common factor of low degree.

The next result recovers exactly the finer parameter and the
degree limit on the multiplier. There are two distinct reasons.
Rotation coincidences are too expensive unless all half-fibre
rotations stabilize the ratio. And a multiplier of higher degree,
even when it can buy more common zeros, leaves too few coefficients
to pay for exchanging the remaining roots.

**Theorem.** Work over any prime $p\ge p_{\rm BLS}$ with
$2^{30}\mid p-1$, with any positive
interleaving width $w$. Normalize the smooth evaluation coset
to $\mu_n$, where $n=256h=2^{30}$. Write $Y=X^{2h}$ and $Z=X^h$.
Let $\mathcal L$ be any list of messages $F\in\mathbb F_p[X]^w$
of degree below $32h$ having at least $34h$ physical agreements
each with one arbitrary word. Suppose the differences from one
member span dimension at most two in $\mathbb F_p(X)^w$ over
$\mathbb F_p(Y)$. If $|\mathcal L|\ge B=\lfloor p_{\rm BLS}/2^{128}\rfloor$,
then every message has the form
$$
 F=F_0+C(X) f(Z),\qquad \deg C<h,\qquad \deg f<32,
$$
for one common nonzero vector polynomial $C$ and scalar polynomials
$f$ over $\mathbb F_p$. Moreover $C$ vanishes at more than $0.9076h$
physical sites. More than 63.04% of the messages agree with one
common scalar word on 33 labels, with fewer than $h/2$ misses
across the corresponding physical fibres even counting every
common zero there as a miss.

All hits in this statement are physical. There is no assumption of
complete fibres or a formula for the received word. The hypothesis
on the rational span remains essential to this proof. The conclusion
allows arbitrary scalar prediction frequencies at each finer label.
Even the [scalar palette problem](list-structure.md#5-the-remaining-mathematical-question)
occurs within the conclusion.

This is a written proof with an [exact numerical replay](../../../scripts/probes/probe_list_physical_descent.py).
The other numerical inputs are the [pair classification](list-reciprocal-matching.md),
[ratio transfer](list-ratio-height.md) and [uniform anchor bound](list-uniform-anchor.md).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListPhysicalDescent.lean)
covers the sampling inequality, deletion charge and final numerical
contradiction. The algebraic and probabilistic reductions are written
below.

## 1. Coarse fibres and two generators

Let $V$ be the rational span in the statement. Write polynomials
in the residue basis $1,X,\ldots,X^{2h-1}$ over $\mathbb F_p[Y]$,
in each interleaved component. The polynomial members of $V$ form a
free module over this principal ideal domain, of rank $\dim V$ by
clearing denominators. Choose a basis with independent leading
coefficient vectors in the residue representation. To achieve this,
in a dependence of leading vectors subtract polynomial multiples of
the other generators from a generator of largest participating degree,
cancelling its leading vector. This invertible basis operation decreases
the sum of degrees. In such a basis the degree of a combination is
the maximum of its individual shifted degrees.

Consequently a rank-two basis $A,B_1$ with $Y$-degrees $e_1,e_2$
has $J=32-e_1-e_2$ free scalar coefficients below physical degree
$32h$. Both generators must be active ($e_i<16$), since the original
differences span $V$. An affine translate of this bounded module
contains the list. For smaller rank, the dimension is at most 16.

In any remaining difference space of ordinary dimension $j>0$ within
this module, imposing the vanishing of the highest
$\lfloor(j-1)/2\rfloor$ vector coefficients leaves a nonzero member.
Each coefficient costs at most two scalar conditions after higher
ones have vanished, by the reduced basis. Thus the number of common
physical zeros in units of $h$ is at most
$$
 c_j=32-2\lfloor(j-1)/2\rfloor .
$$
A common vector zero must be a root of any nonzero component.
With rational rank one the corresponding bound is $32-2(j-1)$.

If at most $ch$ sites are constant on an affine space and each
variable site admits at most $P$ list members matching there,
the population is at most $(256-c)P/(34-c)$. Count the hits at
variable sites in two orders and use monotonicity in $c$.
At each variable site one may impose a single nonconstant scalar
coordinate of the hit. This gives
$$
 P_0=1,\qquad P_j=\left\lfloor P_{j-1}(256-c_j)/(34-c_j)\right\rfloor .
$$
All dimensions through 30 cost less than $B$. For a remaining
rank-one space use instead
$R_0=1$, $R_j=\lfloor R_{j-1}(224+2(j-1))/(2j)\rfloor$.
These bounds also apply after taking additional affine constraints.
It suffices to study $J=31,32$.

## 2. Counting rotation coincidences

Let $G$ be the gcd of all scalar components of both generators,
and put $g=\deg G/h$ in this section. Remove $G$. At every physical
site the resulting evaluation of the two generators has rank one
or two. At rank one it gives a projective row in two coordinates.
Group equal rows **within a coarse fibre**. One linear condition
at a coarse label can make an entire such class constant.

Here is a bound on any $s$ selected classes with sizes $q_i h$,
unless the generators descend to a scalar direction over
$\mathbb F_p(Z)$.
$$
 g+\sum_i q_i\le 2(34-J)+2s/3. \tag{1}
$$

If the two vectors are independent over $\mathbb F_p(X)$, a
nonzero two-row minor of the two generators after division by $G$
has degree below $(2(34-J)-2g)h$. Every rank-one site is a root.
This gives (1) immediately. This case permits genuine vector
alphabets without projecting away any agreement condition.

Otherwise write the two generators as a common vector times
relatively prime scalars $a,b$. To do so, clear the denominator
of the scalar relation and use coprimality component by component.
The common vector after removing $G$ has no common zero. Thus
the projective rows are the values of $a/b$, including infinity.
Their stabilizer among rotations of order dividing $2h$ has size
$\delta h$. If $\delta\ge1$, invariance under the subgroup of order
$h$ gives $a/b\in\mathbb F_p(Z)$ by the fixed field of $X\mapsto\omega X$.
This rational ratio is outside $\mathbb F_p(Y)$ by independence.
Since the extension has degree two, $V$ is one-dimensional over
$\mathbb F_p(Z)$.

Otherwise $\delta\le1/2$ by dyadic divisibility. For a nonstabilizing
rotation the nonzero polynomial
$a(\omega X)b(X)-a(X)b(\omega X)$
has degree below $(2(34-J)-2g)h$. Each ordered pair in a class is
related by a unique rotation, with at most $\delta h$ stabilizing
partners per site. Consequently
$$
 \sum_i q_i(q_i-\delta)
 \le(2-\delta)(2(34-J)-2g).
$$
Use $q_i^2\ge2q_i-1$ and $1/(2-\delta)\le2/3$ to obtain (1).

## 3. Following the constraints

After taking scalar hit constraints, let $a_0$ count coarse labels
carrying two independent conditions on the two generator coefficients
there, and $s$ count those carrying one. Write $j=J-2a_0-s$.
On taking differences the constraints are homogeneous. They cut
out a polynomial module before the physical degree cutoff. At a
label $y$ the possible coefficient pairs in this unrestricted module
are exactly the kernel of the imposed rows there, since polynomial
interpolation can assign independent values at distinct labels.

Reduce the new module basis as in Section 1. If both generators
remain active, its bounded part has **the same image** at each
label, since it contains the two basis vectors and their constant
linear combinations. If only one remains active, the bounded
difference space has rational rank one and the $R_j$ estimate
applies. Dimension zero costs one.

With both active, outside the zeros of $G$ a fresh coarse label
has no constant sites. A singly conditioned label can have constant
sites only in the class of its imposed row. Rank-two evaluations
there still vary. A doubly conditioned label costs at most $2h$
sites. Hence by (1) the bound on constant sites in units of $h$ is
$$
 c=\min\{c_j,\ 2a_0+2(34-J)+2s/3\}.
$$
At any variable site take a single nonconstant scalar coordinate
of its vector prediction and impose that part of the hit. This
decreases the bounded dimension by exactly one. Charge the child
state $(a_0,s+1)$ at a fresh label or $(a_0+1,s-1)$ at a singly
conditioned one. The child bound still counts messages with the
original required number of **full vector** hits.

Let $x,y$ be the respective child bounds, taking $y=x$ if $s=0$.
At most $2sh$ sites can enter the second state. The resulting bound
for the node is
$$
 \left\lfloor\frac{(256-c)x+2s\max(0,y-x)}{34-c}\right\rfloor.
$$
Take the maximum with $R_j$ when $j\le16$, then the minimum with
$P_j$, starting with $P_0,P_1$. The replay gives the following
bounds in the absence of scalar descent.

| $J$ | Population at most |
|---:|---:|
| 31 | 14,252,612,710,046,274,227,928,591,010,890,050,263 |
| 32 | 28,476,451,128,457,386,266,917,002,625,751,343,421 |

Both are less than $0.185B$. This proves the forced descent to
one scalar direction.

## 4. The choice between 31 and 32 coefficients

Take a polynomial generator $C$ of the rational line over
$\mathbb F_p(Z)$, primitive in the residue basis modulo $h$.
Divide the residue coordinates by their polynomial gcd to get
this generator. Bézout in those coordinates shows that every
polynomial member of the line is $C f(Z)$ for polynomial $f$.
The number of available coefficients of $f$ is
$32-\lfloor\deg C/h\rfloor$. Since $J\ge31$, only $\deg C<h$
and $h\le\deg C<2h$ remain.

For the rest of the proof take exactly $B$ messages from the list.
Redefine $gh$ to be the number of physical sites where $C$ is the
zero vector. In the second case $g<2$. We show this case is
impossible. It is here that the physical placement of the zeros
matters. They can occur in any distribution across the 256 labels.

Independently choose one uniform site from each $Z$-fibre. Erase
its label if $C$ vanishes there. Otherwise the received symbol after
subtracting $F_0$ either prescribes one scalar value of $f$ or has
no solution. In the latter case assign an arbitrary scalar. This
only enlarges the hit probability. Let $J_f$ be the number of sampled
agreements on the resulting active labels. Use $\mathbb E$ for
sampling, adding a uniform choice of message when $f$ is unspecified.
Then $\mathbb E J_f\ge34-g$ for every message.

Any 31 active labels admit at most one of these scalar polynomials
through all 31 values. The active probabilities sum to $256-g$.
By independence and the elementary symmetric mean inequality,
$$
 \mathbb E\binom{J_f}{31}\le
 A(g):=\binom{256}{31}(1-g/256)^{31}/B.
$$
The decisive inequality is pointwise in the sample.
$$
 \binom j{31}\ge 32+496(j-32)+465[j<32]. \tag{2}
$$
For $j\le30$ the right side is negative. There is equality at
31, 32 and 33. Beyond 33 use the increasing first differences.

Since $A(g)-32-496(2-g)$ is convex and negative at 0 and 1.975,
we have $g>1.975$. Now $A(g)<42.283$. Let the expected number of
messages with $J_f\ge32$ be $vB$. Inequality (2) implies
$$
 v>0.977,\qquad
 \mathbb E\binom{\#\text{active labels}}{30}
 \le\binom{256}{30}(1-g/256)^{30}<5.845B. \tag{3}
$$
Thus the possibility of losing agreements during sampling has
already been paid for by the 31-subset count.

## 5. Exchanges in the sampled list

For every retained message choose one selector $T$ of 32 active
agreements. Selectors have pairwise disjoint collections of
31-subsets, called shadows here. Define $t_a$ to be the number of
pairs of $T$ of product $a$. For a deleted pair $Q$ of product $a$
put $w_Q=\min(1,4/t_a)$, except that antipodal deletions have
$w_Q=0$. Write $m_Q$ for the number of retained selectors through
the 30-set $T\setminus Q$. Sum over the marked pairs of all retained
messages.

### A small loss in the square-root weights

The number of antipodal deletions is at most
$128\binom{254}{29}/30<3.27B$, by charging each of their 30 shadows
containing the pair. Apart from these, the loss against unit weight
at a product of multiplicity $t$ is $(t-2\sqrt t)_+$.
Assign a 31-shadow with $j$ pairs of that product price
$p_j=(j-4)_+/41$. The total over the shadows of $T$ is
$$
 (32-2t)p_t+2t p_{t-1}\ \ge\ (t-2\sqrt t)_+
$$
for $1\le t\le16$, by squaring when the right side is positive.
This works because pairs of a fixed product form a matching.

There are 128 products each with $r=127,128$ pairs on the full grid.
A 31-set containing $t$ full pairs and $j$ isolated vertices of the
matching uses $l=31-2t-j$ more single endpoints. Its count is
$$
 \binom{256-2r}j\binom rt\binom{r-t}l2^l.
$$
Summing the prices over all these shadows costs less than $7.69B$.
Consequently
$\mathbb E\sum\sqrt{w_Q}\ge(496v-11)B$.
Each occupied 30-core pays one unit in the sum of $1/m_Q$.
Cauchy–Schwarz over samples, selectors and deletions gives
$$
 \mathbb E\sum w_Qm_Q\ge (496v-11)^2 B/5.845. \tag{4}
$$

### How much one gained pair can cost

For an active exterior label write
$U(x)=x(w(x)-f(x))/L_T(x)$, using $w$ here for the sampled scalar
word. If the nonzero level sizes are $\ell_i$, put
$N_T=\sum_i\binom{\ell_i}2$. As in the
[exterior graph proof](list-exchange-cycles.md), a gained pair
$E=\{x,y\}$ lies in one such level precisely when its product equals
the deleted product. In that case its weight across all deletions
is at most four. Otherwise it costs at most one with a possible
second unit if two deleted pairs are in a double bucket. Larger
buckets are product buckets or antipodal deletions by the
[pair classification](list-reciprocal-matching.md#3-read-1-backwards).
We have used the fact that extensions of a 30-core by distinct
selectors are disjoint pairs, so for fixed $T,Q,E$ there is at
most one neighbour.

A double bucket has two disjoint pairs whose four sites lie in $T$.
Each marked selector has 28 shadows containing them and avoiding
the two sites in $E$. The total additional cost over the sample is
at most
$$
 \left(374\binom{256}2+128\cdot15876\right)
 \binom{250}{27}/28<3922B.
$$
Paying once per deletion for the original message, once per exterior
pair and then for the possible excess gives
$$
 \mathbb E\sum w_Qm_Q
 \le (496+\binom{224}2)vB+3922B+3\mathbb E\sum_T N_T. \tag{5}
$$

## 6. Why very large levels are scarce

A nonzero level $c$ of size $\ell$ gives the Laurent reference
$V=f+cL_T/Z$ with exactly $m=32+\ell$ agreements on the active
labels. Distinct references share at most 32 agreements.
For fixed $V$ the coefficient of $Z^{31}$ fixes $c$ and the pole
coefficient fixes the product of $T$. We will use
$$
 \binom\ell2\le11\ell+\tfrac12\ell(\ell-23)_+.
$$
The first term costs at most 2464 per message. For the excess there
are two regimes.

**Moderate references.** Fix $56\le m\le90$ and a core of $i\le32$
labels. Shortening references through the core leaves sets of size
$m-i$ on at most $256-i$ sites, with intersection at most $32-i$.
Whenever the denominator is positive, the number through the core
is at most
$$
 J_i=\left\lfloor
 \frac{(256-i)(m-32)}{(m-i)^2-(256-i)(32-i)}
 \right\rfloor .
$$
This follows by Cauchy–Schwarz on the site degrees, counting ordered
pairs in the same set separately. Count references by their
$\binom mi$ cores. For each reference, 31 sites of a selector
determine the last one by its product, so at most
$\binom m{31}/32=\binom m{32}/(m-31)$ selectors occur.
The message-level incidence count at this $m$ is therefore at most
$$
 \min_i\frac{\binom{256}i J_i\binom{m-i}{32-i}}
                    {\binom{32}i(m-31)} .
$$
Multiplying by $(m-32)(m-55)/2$ and summing costs less than $179.344B$.

**Large references.** At 91 or more agreements there are at most
169 references in all by trimming to 91 and using $J_0$. Those with
at most 144 agreements thus cost at most
$169\binom{144}{31}\binom{224}2/32<0.026B$.

At most one reference can have 145 or more agreements, since two
would share at least 34. Each selected message using this reference
must have an original physical hit outside its 32 fibres where $C$
is nonzero. Indeed $32h+gh<34h$. That site prescribes $f(z)$, hence
a **nonzero** value of $L_T(z)$, whether or not the site was sampled.
Its product was already fixed. The
[uniform anchor bound](list-uniform-anchor.md) gives at most
$498754188099841970138760754$ selectors per site for this reference.
Multiplying by $n$ and $\binom{224}2$ costs less than $86.801B$.

Combining these bounds gives
$\mathbb E\sum_T N_T<(2464v+267)B$.
Equations (4) and (5) would imply
$$
 (496v-11)^2/5.845\le(496+24976)v+3922+3(2464v+267).
$$
At $v=0.977$ the left side exceeds the right by more than 1541,
and the gap is increasing thereafter. This rules out $\deg C\ge h$.

## 7. The last scalar direction must lose almost a whole fibre

In the remaining case $\deg C<h$, a sample carries scalar polynomials
of degree below 32. Merely counting 32-subsets and using the supporting
line through 33 and 34 gives $g>0.378$. To see considerably more,
keep all the possible choices of 34 sites when a sample has extra
agreements. They have to coexist with each other and with all the
other choices through every 31-core.

As before take any $B$ messages, with the same $F_0$ and $C$.
At a nonzero site for $C$ where the data are inconsistent, use a
sampled scalar outside the values of these messages. This is possible
since $B<p$. Thus sampled hits now count exactly the physical hits
off the common zeros.

Write $D=\binom{34}3=5984$. In a sample with $A$ active labels give
each 34-selector of a message with $j\ge34$ agreements weight
$1/\binom{j-31}3$. Let $M$ be the total weight. The contribution
of the message is
$$
 \phi(j)=[j\ge34]\binom j{31}/D .
$$
For a 31-core $I$, each such message containing it contributes one
unit in total through $I$. If $m_I$ counts these messages, then
$\sum m_I=DM$. Counting other messages through the same core gives
$\sum m_I(m_I-1)$ directed choices, weighting the starting selectors.
It is at least $D^2M^2/\binom A{31}-DM$ when $M>0$.

### Counting the triples in a ratio bucket

Fix a starting selector $T$ and a deletion triple $Q$. Each other
message through $T\setminus Q$ has at least three new agreements
outside $T$ by interpolation. It supplies at least three unordered
pairs $E=\{x,y\}$ of new sites. For fixed $Q,E$ there is at most one
such message and
$$
 \frac{L_Q(x)}{L_Q(y)}
 =\frac{(w(y)-f(y))/L_T(y)}{(w(x)-f(x))/L_T(x)} .
$$
The values are nonzero. We bound the number of possible $Q$ for
each fixed $E$.

For nonantipodal $E$, remove triples containing a pair of product
$xy$. All remaining buckets have size at most five except for a
bound of six at spacing with 2-adic valuation six. Here are the
details of the [finite check](../../../scripts/probes/probe_list_triple_ratios.cpp).
Equality of two ratios transfers under rotation, odd powering and
reduction to the auxiliary prime 998244353 by the
[cubic ratio theorem](list-ratio-height.md). These operations preserve the excluded products.
Normalize the anchor exponents to $0,v$ where $v=1,2,4,8,16,32,64$.
With generator $3^{(998244353-1)/256}$, multiply the three single-root
ratios for each allowed triple and sort. The maxima in order are
$5,5,5,5,5,5,6$. The auxiliary field may overcount. Restoring
the excluded triples costs at most $t_T(xy)$, since any chosen
pair fixes the remaining root by a fractional linear equation.

For antipodal $E$ fix the first deleted root. The required ratio on
the other pair is then fixed. As the first root varies its individual
ratio is injective. By the pair classification, at most two first
roots can yield a bucket larger than two, with pair ratio 1 or
$x/y$. Such a bucket contains at most 16 pairs among the other
33 sites. Counting each triple three times gives
$(2\cdot16+32\cdot2)/3=32$.

There are at most 222 pairs of spacing of valuation six on the
exterior sites, and at most 111 antipodal pairs. Each product occurs
at most 111 times among those sites. Summing the charges bounds
three times the directed choices of a starting selector by
$$
 U=5\binom{222}2+222+27\cdot111+111\binom{34}2=188145.
$$
Comparing with the core count proves the following in each sample,
including the case of zero weight.
$$
 M\le\frac{\binom A{31}}D\left(1+\frac U{3D}\right).
$$

### Recovering the dominant physical predictions

The integer function $\phi$ is convex in the sense of nondecreasing
first differences, and $\phi(j)\ge j-33$. Therefore
$$
 1-g\le\frac{\mathbb E M}B\le
 \frac{\binom{256}{31}}{BD}(1-g/256)^{31}
 \left(1+\frac U{3D}\right).
$$
The right side minus $1-g$ is convex and negative at 0 and 0.9076.
Thus $g>0.9076$, and substituting this in the upper bound gives
$\mathbb E M<0.0924B$.

For a given message let $p_i$ in decreasing order be the probabilities
of actual hits off the common zeros in the 256 fibres. Their sum is
at least $34-g>33$. Suppose the largest 33 sum to at most 32.5.
Reduce coordinates to make the full sum 33. This can only decrease
the expected value of $\phi$. The reduced probabilities are majorized
by $(1^{32},1/2,1/2,0,\ldots)$, by comparing partial sums. For two
independent Bernoulli variables at fixed sum of probabilities,
the conditional expectation given the remaining count $j$ depends
on the product of the two probabilities with coefficient
$\phi(j+2)-2\phi(j+1)+\phi(j)\ge0$. Making them more unequal can
only decrease this expectation. The majorizing vector therefore
gives a lower bound of $1/4$ from its two successful half-chances.

It follows that more than $0.6304B$ messages have 33 fibres on which
they hit at more than $32.5h$ sites off the common zeros. Each of
those fibres has a strict majority of all $h$ sites prescribing the
same scalar prediction. These predictions define one word shared
by all the messages, with arbitrary values when there is no strict
majority. The conclusion holds for every $B$-sublist. Averaging over
them gives the same fraction of the whole list.

There must still be a physical hit outside the selected 33 fibres,
since $g<1$. Its label and its prescribed scalar can vary between
messages. Nothing here forces the majority word to be a rational
word of small pole degree. The remaining scalar problem and higher
rational ranks are both open.

Run the [arithmetic check](../../../scripts/probes/probe_list_physical_descent.py)
from the repository root.

~~~sh
python3 scripts/probes/probe_list_physical_descent.py
~~~

The pair classification, cubic ratio theorem and uniform anchor bound
have separate replays linked in their respective notes.
