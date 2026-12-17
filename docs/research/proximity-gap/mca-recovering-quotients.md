# One exceptional challenge can hide every quotient

A tempting inverse conjecture is that enough bad challenges must
come from one hidden power map. One way to state it is to mark
agreement sets of the desired size, allow a small correction to each,
then recover the map from the ratios of their locators.
At the BLS half-rate crossing this conjecture fails in a sharp way.
Deleting one label restores a unique large quotient.

Let $m=2^{22}$, $n=256m$, $k=128m$, $\delta=m/16$, and let $G=\mu_n$
in the BLS scalar field. Let $K$ be the algebraic closure. We allow
**any** equicardinal corrected sets $T_i\subseteq G$ satisfying
$|T_i\triangle S_i|\le\delta$, without requiring that they be agreement
sets. As in the [inverse theorem](mca-fiber-compression.md#recovering-a-hidden-partition-from-the-witnesses)
measure the recovered field by
$$
                  \mathcal L=K(L_{T_i}/L_{T_j}:i,j).
$$

**Claim.** There are more than the BLS budget of bad labels with marked
sets of size $A=132m+2451$ such that every correction gives $\mathcal L=K(X)$.
After deleting one distinguished label, the remaining family still
exceeds budget and has a correction giving $\mathcal L=K(X^m)$.
Every correction of index at least $6m/7$ on that remaining family
gives the same ratios.

This is a written counterexample using the
[phase counts and BLS separation](mca-phase-collisions.md) as inputs.
It concerns arbitrary prescribed marks. An inverse theorem free to
select the marks or discard labels could survive this example.

## Bringing the exceptional direction back into the affine chart

Use the eighth-root construction with 1,710 groups of 2,452 sites on
each pole. Choose translations avoiding label zero. We can simply
translate all labels together at the end, since the field is larger
than the number used, and absorb the translation into the first
received row. The second row vanishes on all ordinary sites. There
the pair remains $(W,0)$, with
$$
 W=H(X)L_{T_*}(X^m)/(X^m(X^{2m}-1)),\qquad \deg H=m-1 .
$$
Interchange the rows, take reciprocal labels, and divide each message
by its old label. This preserves every marked witness and its badness.

The new zero label has the zero message on all $254m$ ordinary sites.
It is bad on **every** $A$-subset there. Otherwise a polynomial $f$ of
degree below $k$ would represent $W$ there, forcing
$H L_{T_*}(X^m)-X^m(X^{2m}-1)f$ to vanish at more than its degree.
Its leading term has degree $132m-1$ and cannot cancel. This is where
the freedom to mark an arbitrary subset matters.

## Choosing a single incompatible mark

Keep all original masks, including the supplementary hits. Fix any one
of their agreement sets $S_1$. We construct the zero mark $S_0$ so that

1. $|S_0\setminus S_1|\ge57m$.
2. For **every** involution $x\mapsto-x$ or $x\mapsto a/x$,
   $a\in G$, the signed function $1_{S_0}-1_{S_1}$ takes unequal values
   on more than $2\delta$ two-element orbits.

There are at least $254m-A>57m$ ordinary sites outside $S_1$. Include
$57m$ of them and another $A-114m$ ordinary sites, disjoint from the
first ones. Fix $114m$ further ordinary sites. We will choose exactly
half of these last sites to complete the mark.

For any one of the involutions there are at least $57m-1$ two-element
orbits meeting the variable sites, since at most two points are fixed.
Take one variable endpoint of each such orbit. After specifying all other
bits, equality of the two signed values forces that endpoint, if it is
possible at all. Even inequality has at most one binary choice if equality
was possible. To cover the case where both choices give inequality, record
the actual bit at every exceptional endpoint. The number of unrestricted
binary strings that violate condition 2 for this involution is at most
$$
                    2^{57m+1}(2n+1)^{2\delta}.
$$
Indeed encode an exceptional set and its bits by at most $2\delta$
slots with a blank symbol. Summing over $n+1$ involutions still gives
less than $2^{114m}/(114m+1)\le\binom{114m}{57m}$, so a balanced choice
exists. This argument uses only integer counts.

## Why even a degree-two quotient is impossible

The population is at least
$$
     1+1710\cdot90160309568773188634799233444410678
     =154174129362602152565506689189942259381 .
$$
For any correction, the two distinguished sets still differ on at
least $114m-2\delta$ sites. Write $\mathcal L=K(\phi)$ and
$d=\deg\phi$. All $t$ variable fibers of $\phi$ are complete by the
squarefree divisor argument of the inverse theorem. Each corrected set
supports at most $n$ labels by triple interpolation. Thus
$2^{126}<n2^t$, giving $t\ge96$ and $d\le n/96$.
For an independent component of the collision curve, (4) of the
[inverse theorem](mca-fiber-compression.md#from-ratios-to-complete-fibers)
would imply
$$
 td\le\frac{2n}7\frac{t}{t-34}
 \le\frac{2n}7\frac{96}{62}<114m-2\delta.
$$
This is too small even for the difference of the two corrected sets.

Otherwise the deck group preserves $G$ and has order $d$, a power
of two. If $d>1$ it contains an involution of the specified kind.
The corrected difference is invariant under that involution. At least
one change is needed per asymmetric pair, and only $2\delta$ changes
are available. Hence $d=1$.

The same argument with group size 2,453 and 1,709 groups per pole gives
at least **154083969053033379376871889956497848703** labels at the
predecessor, $520{,}091{,}244$ errors. This number is below budget.
The example at the predecessor refutes a structural statement at this
population, without establishing failure there.

## Identifying the quotient after deleting the zero label

Delete the new zero label and take the correction that drops just the
supplementary groups. The common padding cancels. Every resulting ratio
belongs to $K(X^m)$. Its generated field therefore has index a multiple
of $m$. The inverse theorem leaves only $m$ or $2m$, and ensures
uniqueness among all corrections in its range.

We can rule out the extra factor two using the orientations of the
masks. The two poles together have more than $2\cdot2^{115}$
distinct amplitudes counted separately. Each orientation vector gives
at most one amplitude per pole, so there are more than $2^{115}$
distinct orientations.

Index the quotient by $\mathbb Z/256$. If the degree were $2m$, the
induced symmetry on the quotient would be the half-turn or some
reflection $j\mapsto a-j$. For any two masks write $f_j$ for the
difference of their indicator bits and $D_j=f_j-f_{j+128}$.
The sibling equations give $D_{-j}=-D_j$ at every index, including
the omitted poles. A half-turn forces $D=0$. A reflection forces
$D_{j+a}=-D_j$. For $a=0$ this gives $D=0$ immediately. If
$a\ne0,128$, some even multiple of $a$ is 128 modulo 256. Thus
$D_{j+128}=D_j$ and again $D=0$.

For the remaining reflection we have $f_{128-j}=f_j$ directly.
Consequently for each of the 63 sibling pairs, changes of their two
orientation numbers $s_j,s_{128-j}\in\{-1,0,1\}$ from a fixed mask
are either always opposite ($D=0$) or always equal (the remaining
reflection). This permits at most three choices per pair. Including
the root gives at most $2\cdot3^{63}<2^{115}$ orientations, a contradiction.
The recovered field is exactly $K(X^m)$.

## What if the exceptional label can choose its own witness?

The preceding example let us choose an inconvenient subset of an
exceptionally long agreement set. The following version gives a
message with **exactly** $132m+60$ hits and keeps the other labels
above budget. Keeping the other marks fixed, even a completely
different message for the exceptional label with at least $132m$
hits cannot restore an index of at least $6m/7$. This stronger
obstruction occurs at **520,093,636 errors**. It leaves open
simultaneously changing all the messages and marks.

### Freeing five fibers

In the same shifted phase take one mask for each pole-amplitude pair.
Each mask omits 122 of the 253 ordinary indices other than the padding
index. By averaging there are five omitted indices common to at least
$$
 L=\left\lceil90160309568773188634799233444410678
                    \binom{122}{5}/\binom{253}{5}\right\rceil
   =2251317103464240935200480156018661
$$
of these pairs. Keep exactly $L$. Call the five fibers $V$, the two
poles $P$ and the other $249m$ sites $O$. Use the original $(W,0)$ on
$O$, without swapping the rows. Put $w=\lfloor m/61\rfloor=68759$
disjoint groups of 61 sites on each pole. Each pole serves the amplitudes
retained there. On a group put $(H\beta,H)$ as usual. The translates
can be chosen disjointly avoiding zero. At each choice at most
$2wL^2+L<p/2$ values are forbidden. This gives $wL>B$ nonzero labels
with $132m+60$ marked hits. The sites of $V$ are still completely free.

Choose $A_0\subset O$ of size $k-1$ meeting every pair $\{x,-x\}$
in $O$. This leaves exactly $121m+1$ pairs with only one site selected.
Interpolate $W$ on $A_0$ by a polynomial $f_0$ of degree below $k-1$.
For the zero label choose
$$
                  f_*=f_0+\lambda L_{A_0}.
$$
Fix $R\subset V$ of size $4m+61$, distributed as evenly as possible
over the five fibers. Put $u=f_*$ there and choose $v|_R$ outside the
one-dimensional span of $L_{A_0}|_R$. Thus $A_0\cup R$ witnesses badness.
There are no requirements on the other values of $v$ outside $O$ and the
assigned groups.

Choose $\lambda$ uniformly, the unassigned $u$ values independently
uniformly and the group translates sequentially uniformly subject only
to avoiding collisions and zero. Take the last two choices independently
of $\lambda$. At any fixed site outside $A_0\cup R$ the probability
of accidental agreement with $f_*$ is at most $2/p$, by varying
$\lambda$ or the assigned value. Hence the marked set is exact except
with probability at most $2n/p$.

### What the fixed derivative marks force

Take any equicardinal correction of all the marks by at most $\delta$
sites each. The following argument also applies if the zero mark and
its message are changed. The derivative family has at least $L/2>2^{109}$
distinct orientations. Their different masks remain distinct after
correction, since on ordinary full fibers they differ in at least $2m$
sites. Thus the number $t$ of variable complete fibers of the recovered
map is at least 110 and $d\le n/110$.

An independent collision component would give
$td\le2n/7+34d<153m$ as above. Partition the grid into $m$
transversals of the 256 power fibers so that each transversal contains
at most 153 variable sites. To do this assign the variable sites of
successive fibers cyclically to the transversals, continuing the cycle
across fibers. Fill the unused positions in each fiber arbitrarily.

Take one mark per orientation. The corrected marks differ from their
literal unions of 132 fibers by at most $\delta+62$ sites apiece.
Some transversal therefore has no such differences for at least half
the chosen orientations. On that transversal only the variable sites
can distinguish their masks. The sibling equation
$t_j+t_{-j}=t_{128-j}+t_{128+j}$ for indicator bits gives at most
$1,1,2,3,6$ choices in a quartet with $0,1,2,3,4$ variable entries,
respectively. Each bound is at most $6^{\ell/4}$ for $\ell$ variable
entries. Including the two root orientations and the half lost above
gives at most $4\cdot6^{153/4}<2^{101}$ orientations, a contradiction.

Thus the field is a group quotient. A reflection must preserve the
original signed differences of the masks on the 256 values. Indeed
any mismatch requires at least $m$ changes in the difference, and
the error is at most $2(\delta+62)$. The same applies to any rotation
inducing the half-turn. The orientation count from the preceding
section rules out both symmetries. Therefore only cyclic rotations
of order dividing $m$ remain.

For the specified exceptional mark, every nontrivial such group
contains negation. The $121m+1$ asymmetric pairs in $O$ prevent
invariance of the difference against even one derivative mark,
which there breaks at most one antipodal pair. Thus the index is one.

### Ruling out an alternative message at zero

For an alternative witness $S$ at zero with $|S|\ge132m$, index at
least $6m/7$ would force the group of order exactly $m$. Add its
corrected signed difference against a derivative mark to that mark's
literal 132-fiber indicator. The result has sum $132m$, is integral
and constant on power fibers and differs in $\ell^1$ from $1_S$ by at
most $b=m/8+62<m$. Each value must therefore be binary. In particular
$S$ differs from some union $U$ of 132 full fibers by at most $b$ sites.

There are fewer than $2^{2m}$ possible such sets $S$. Indeed there are
at most $2^{256}$ choices of $U$ and at most
$(b+1)(3n/b)^b$ choices of the changes, by the elementary binomial
bound. We use this smaller count in the pole case as well.

* If $U$ contains a free fiber in $V$, then $S$ contains more than
  $m/16$ sites with independent uniform $u$ values, since
  $\lfloor(m-61)/5\rfloor-b>m/16$. For $r$ such sites the probability
  of fitting any degree-below-$k$ polynomial is at most
  $p^{-\min(r,4m)}$. Indeed the other $|S|-r$ sites leave polynomial
  dimension at most $\max(0,k-|S|+r)$.
* If $U$ contains a pole, at least $130m$ nonpole hits determine a
  unique candidate. On the selected pole, $S$ contains at least
  $m-b$ sites. Fewer than 61 are unassigned. At least
  $\lfloor m/122\rfloor$ different groups must have their translate
  prescribed. Success has probability at most
  $(2/p)^{\lfloor m/122\rfloor}$ by conditioning successively.
  Both estimates survive the $2^{2m}$ union bound.

It remains to consider $U\subset O$. For any candidate $f$ define
$$
 P_f=(Y-\rho)L_{T_*}(Y)-(X-a)Y(Y^2-1)f(X),\qquad Y=X^m,\quad a^m=\rho.
$$
For every $\xi\in\mu_m$ the difference $P_f(\xi X)-P_f(X)$ has at
least $132m-2b$ distinct ordinary roots by intersecting the agreement
set with its rotation. The factor $Y(Y^2-1)$ divides the difference
and has no ordinary zeros. The quotient has degree at most $128m$.
Thus $P_f$ is a polynomial in $Y$. It must vanish on all 132 selected
values because $b<m$. These exhaust its degree in $Y$, and $\rho$
is one of them by evaluation at $a$. The ordinary agreement set in
$O$ is precisely the 132 full fibers less $a$. Indeed $P_f$ has a
simple root at $a$, so cancellation there leaves a nonzero discrepancy.

Two distinct such messages cannot share 128 full nonpadding fibers
because the $128m$ hits would determine the message. Thus there are
at most $\binom{248}{128}/\binom{131}{3}$ candidates, determined entirely
on $O$. Each needs at least one extra hit outside $O$. At any such
site the probability for a fixed candidate is at most $2/p$, including
on $R$ where the coefficient of $\lambda$ is nonzero. The union bound
is less than $14m\binom{248}{128}/(p\binom{131}{3})<1/8$.
Adding the preceding bounds leaves positive probability for all
requirements simultaneously.

The [arithmetic verifier](../../../scripts/probes/probe_mca_fiber_compression.py)
checks the numerical comparisons in both counterexamples. The counting
and polynomial arguments are written proofs.
