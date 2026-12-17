# Inferring a common parameter from approximate row comparisons

## An intrinsic condition

Use the [unequal-class setup](list-unequal-rows.md), including the
threshold $34h-1$, with $M$ at least the minimum production budget
$B=154095187621958656428822154526901524485$. For two physical sites
define their distance by the best match of their ordered prediction
rows under a fractional linear transformation,
$$
 d(x,y)=\min_{T\in{\rm PGL}_2(K)}
 \frac1M\#\{i:F_i(y)\ne T(F_i(x))\}.
$$
Composition gives the triangle inequality. The received symbols
do not enter this distance.

**Theorem.** Ignore at most $h/10$ sites. If at most 256 representative
sites $c_j$ satisfy
$$
 \sum_{\text{retained }x}\min_j d(c_j,x)\le h/400 ,
$$
then at least **99.99 percent** of the messages belong to one
classified family. They have a common representation
$F=F_0+CD^q f_F(R)$ with $\deg f_F\le q$, $\deg C+qh<32h$,
where $R=X^h$ or $R=X^{h/2}+cX^{-h/2}$ with $c\in\mu_{512}$,
and $D$ is its denominator. The sizes of the clusters are arbitrary.

The proof also gives a version with only sparse comparisons at
the end of this note. We cannot infer the distance hypothesis
from the hit count alone.

## 1. A model with different exceptional sets

Measure sizes in units of $h$. Allow a common ignored mass
$\eta\le1/10$. Group the remaining sites in at most 256 classes,
with arbitrary symbols $z_{i,J}\in\mathbb P^1(K)$ per member
and class, and fractional linear maps $T_x$ per site. Member $i$
has an error wherever $F_i(x)\ne T_x(z_{i,J})$. These errors
are separate from misses of the received word.

First we prove classification of the whole list under
$$
 M\ge114\cdot10^{36},\qquad
 \text{error mass per member}\le\delta=1/100 .
$$
In fact we will retain affine relations of the given maps on at
least $217h$ sites. This second conclusion will allow us to add
messages with substantially larger errors afterwards.

### A quadratic witness for many messages at once

Suppose an affine slice of dimension $j\le32$ contains more than
$2^j$ members. On that slice take the evaluation vectors of all
monomials of degree at most two, one vector for each member of
the slice population. Select a basis from these vectors, using at
most $\binom{j+2}{2}\le561$ members. Outside **only their errors**
every quadratic relation expressing a change $T_y T_x^{-1}$ in
one class holds on the entire slice population by linearity in
the monomials. Hence the [point at infinity argument](list-mobius-rows.md#3-returning-to-the-original-messages-through-one-direction)
applies and supplies a direction $H$. Delete its zeros. On the
remaining sites of each class the transitions themselves are
affine. The rows of the slice population are nonconstant there,
since $H$ belongs to its difference space, using its actual
affine span for $j$.

If the full affine dimension were at least 45, discard also the
errors of 46 affinely independent messages. There remain more than
$$
 (224-0.1-607/100)h>217h
$$
sites. Their affine directions number at most 256. Sixth powers
of the difference space of these 46 messages have dimension at
least $6\cdot44+1>256$ by distinct degrees, a contradiction
since they are determined by the remaining sites. So one affine
basis of the full list requires at most 45 members. Delete their
errors instead to get the same affine relations on the full list.

Section 1 of the [unequal-class proof](list-unequal-rows.md)
now works with 217 in place of 224 in the lower bound on retained
sites. The dimension-28 population bound is below $76\cdot10^{36}$,
so the full affine dimension is at least 29. The same sixth
powers give at most 273 parameters, and both symmetry comparisons
still hold with $L=217$. Thus we obtain the desired classification
and the affine relations. For the rest of the argument suppose
no such slice exists.

## 2. The stopping comparison with errors

Fix classes by specifying their latent symbols. Let their total
mass be $32-e$ and denote the sum of squares of the remaining
class masses by $S$. Their sum is $224+e-\eta$. If $e\le-2\delta$
the population is at most one since any two survivors agree
on at least $32h$ sites. Otherwise use $e_+=\max(0,e)$ and stop
if
$$
 S\ge 5(e_++10\delta)^2+112+e_+/2 .
$$
We also stop whenever $e\le4$. We claim that at any such stop,
if there are at least four survivors, all their cross-ratios
belong to a parameter field of index $d\ge h$.

For a constant cross-ratio field take $X^h$. Otherwise, if the
index were below $h$, this would be witnessed by at most ten
members. Normalize three anchors, include one more member with
nonconstant coordinate, then at most six more for successive
strict field enlargements. The first index is below $64h$, and
each strict enlargement halves it or better.

Write $u,v$ for the union masses of their errors on selected
and remaining classes respectively. We have $u+v\le10\delta$.
Remove the common sites of this tuple on the selected classes.
The shortened degree is below $(e+u)h$, since the tuple agrees
on the selected classes outside those errors. On remaining
classes discard the other $vh$ errors. Their Euclidean norm
as a vector of losses in the different classes is at most $v$.
The [incidence and symmetry comparisons](list-unequal-rows.md#2-five-times-the-squared-degree-bounds-accidental-pairs)
applied to this tuple give
$$
 \sqrt S < v+\sqrt{5(e+u)^2+112+e_+/2}.
$$
For $e\ge3$, the derivative of the square root in $u$ exceeds
one. Thus the largest possible right side puts all the errors
on selected classes, contradicting the displayed stopping
condition. For $3\le e\le4$ it is also smaller than
$(224+e-\eta)/16$ by comparison of squares at both endpoints
and concavity of their difference. For $e<3$ the bound
$0.1+\sqrt{5(3.1)^2+114}<223/16$ suffices. Both would contradict
Cauchy. This proves the claim and ensures that every nonterminal
node still has $4<e\le32$.

## 3. The terminal price

A valid terminal population bound is
$$
 K(e)=288+2\cdot4^e\exp\left(0.694\,
                 \frac{4(e+1)\delta}{1-2\delta}\right). \tag{1}
$$
We need only prove it for populations $N>288$ and $e>-2\delta$.
Use the field from Section 2. Let $m$ be the number of distinct
conjugates of the pole in [projective descent](list-pole-conjugates.md).

For $m\le2$ the ordinary ratio field has index at least $h/2$.
If $m=1$ the affine dimension $j$ is at most 32, hence $N\le2^j$
by Section 1. For $m=2$ the same inequality holds even for larger
$j$. Indeed after passage to the quadratic parameter $U$, impose
the common relation between $f(U)$ and $f(-U)$ from the
[two-pole proof](list-pole-conjugates.md#4-two-poles-give-a-choice-of-signs)
on the affine span of the resulting coefficient vectors. These are
quadrics after clearing denominators and comparing coefficients.
At infinity their leading terms give $g(U)g(-U)=0$ for a direction
$g$, impossible unless $g=0$. Affine Bézout gives $N\le2^j$.
The change to coefficient vectors preserves the affine dimension.

Take an affine basis of these $j+1$ members. Outside their errors
they agree on the selected classes. The degree after this common
shortening is below $(e+(j+1)\delta)h$ even if the lower bound
on the common mass is negative. The ratio field index gives
$$
 j\le1+2(e+(j+1)\delta),\qquad
 j\le1+2e+\frac{4(e+1)\delta}{1-2\delta}.
$$
This proves (1) since $\log 2<0.694$.

For $m\ge3$ use the [uncancelled-pole argument](list-mobius-rows.md#shortening-with-uncancelled-poles).
Interpolate the fixed predictions on selected sites, replacing
infinite predictions by zero, and divide the differences by the
vanisher there. If needed trim those sites to leave degree at
least one at infinity. Each section has at most $\delta h$
uncancelled simple poles. The levels increase in the determinant
formula by $2r_i/d$, where $r_i$ counts its poles. Using the
three-conjugate test weights instead of the two-conjugate weights,
the resulting payment is at least $(1-6\delta)N$. Explicitly, for
$E=\max(1,eh-1)$ the scalings and contact bounds are the same as
for sections with degree bound $E$ at infinity. In
[the three-pole calculation](list-pole-conjugates.md#3-a-smaller-subset-count-for-three-or-more-poles)
the sum $3\sum q_i/2$ increases by $3\sum r_i/d$, so the total
$1+2k_i-3q_i$ loses at most $6\delta N$.

Use $r=\max(1,\lceil3e\rceil)$ tests. If one level is $-x<0$
then $(N-2)x\le N(r/3+2\delta)$, hence $x\le2r/3$. The zero-level
bound of 128 is applied on the original grid using the original
messages. Payment by subsets of size $q+1$ in
[formula (3)](list-unequal-rows.md#3-the-cost-of-a-terminal-family)
is unchanged. After division by $1-6\delta$, the resulting
bound is at most $288+2\cdot4^{(r-1)/3}$ by exact comparisons for
$1\le r\le96$. This suffices when $e\ge0$. At $e<0$ the direct
$r=1$ price is below 150. This finishes (1).

## 4. The same integral with modified prices

In the recursion of the [unequal-class proof](list-unequal-rows.md#4-unrolling-the-count-without-choosing-a-fixed-number-of-classes)
count only hits where the model is correct. A single such hit fixes
the latent symbol on its class. The denominator is now bounded
below by $e+2-\ell$ with $\ell=0.1+\delta+1/h$. Use exactly this
lower denominator in the clock integral, with no further correction.
For a final class of size $b$, (1) is also a valid price if
$e-b\le-2\delta$ since it exceeds one. In the last numerator
the exponential correction in (1) can be enlarged by using $e$
instead of $e-b$.

Use the same dual parameters and the same one-variable envelope
as before. In (5) the two changes are to replace the prefactor by
$$
 256\cdot288+136\cdot4^e
 \exp\left(0.694\,\frac{4(e+1)\delta}{1-2\delta}\right)
$$
and the exponent by
$$
 256u-(e+2-\ell)t-(224+e)y
 +\tfrac1{10}\max(y-u,0)+z[5(e+10\delta)^2+112+e/2].
$$
Here $u$ is the envelope parameter. The common ignored mass
changes the linear terms by $\eta(y-u)$. Both those terms use
the actual total mass, $256-\eta$ initially and $224+e-\eta$
at the last parent. The endpoint maximum is still valid.
Use tail denominator $2+l-\ell$ on a residual interval starting
at $l$. The [rational replay](../../../scripts/probes/probe_list_row_errors.py)
gives a total upper bound
$$
 113351356454699022163890630589131421480
 <114\cdot10^{36},
$$
a contradiction. Thus the model with individual error allowance
has the claimed representation and the affine transitions on
at least $217h$ sites.

## 5. From a small mean to much larger individual errors

Assign sites to their nearest representatives, choosing minimizing
transformations independently and taking the predictions at the
representatives as latent symbols. The mean error mass is at most
$1/400$. By Markov at least $3M/4>114\cdot10^{36}$ messages have
error mass at most $1/100$. Apply the result just proved. Write
$V$ for the difference space of this core and $F_0$ for one core
member.

In fact every message of error mass at most **25** descends on
the same line. Put $\Delta=F-F_0$. At least $192h$ sites remain
where the affine transitions of the core hold and this message
also follows the model. Thus
$$
 \dim(V^6+\Delta V^5)\le256
$$
because these sites determine all products and the row
transformations rescale both spaces by the same sixth power.
Take a nonzero $w\in V$. Dividing by $w^6$, the first space lies
in $K(R)$ and the second in $(\Delta/w)K(R)$. If $\Delta/w$
were outside the field the intersection would be zero. But the
sum of dimensions is at least $(6\cdot28+1)+(5\cdot28+1)>256$
by distinct degrees, a contradiction. Thus every such message
belongs to the same affine line over $K(R)$. Clear common factors
jointly to obtain the representation. Markov at 25 now gives
the stated fraction.

## 6. A sparse comparison criterion

We can even avoid specifying representative sites. Suppose the
retained sites form at most 256 disjoint regular undirected graphs
of positive degree, each with normalized spectral gap at least
$\gamma>0$. Choose a uniformly random retained site and a uniformly
random neighbor. Write $a$ for their mean distance $d(x,y)$.
If $a/\gamma\le1/409600$, the same 99.99 percent conclusion holds.

Here the transformations on different edges need not be supplied
or consistent. To align rows, sample an infinite shared sequence
of independent uniform message indices. At each site send the
first three distinct observed values in order of appearance to
$0,1,\infty$, completing the map arbitrarily for fewer values.

For any pair, first identify the two sets of predictions by an
optimal transformation, costing a disagreement fraction $d$.
While the previously discovered values coincide in order, let
$p$ be the fraction of indices giving a new value in either row.
When $p>0$, at the next discovery the probability of a mismatch
is at most $d/p$. If it occurs the final normalized rows disagree
on at most a fraction $p$ since the previously seen values still
correspond. This costs at most $d$ per discovery. If $p=0$
there is no further cost. After three successful discoveries
the maps are uniquely aligned, costing at most $d$ more. So
the expected normalized disagreement is at most $4d$.

On each graph and for each message use the coordinate vectors
indicating its normalized symbols. The spectral gap inequality
bounds disagreement between two independent uniform vertices by
edge disagreement divided by $\gamma$, by summing the variance
bounds over the coordinates. Disagreement with a most frequent
symbol is at most that independent-pair disagreement.
Averaging gives a common normalization and one latent symbol per
message and component with mean error mass at most
$4\cdot256a/\gamma\le1/400$. Invert the normalizing maps and use
Section 5.

This gives sufficient conditions for recovering a dominant line.
It allows a few outsiders, as required by the
[three-outsider construction](list-mobius-rows.md#6-three-extra-messages-can-destroy-the-pattern).
The arguments in this note are written proofs with a rational
replay. They have not been formalized as a complete Lean theorem.
