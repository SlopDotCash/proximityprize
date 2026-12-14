# Two fixed progressions of squares and an exact intersection test

The [list bound for products](paley-noisy-products.md) gives
excellent recovery for small multipliers. To measure the quadratic
sign one needs the **leading error** in recovery. Here two
geometric progressions of nonzero squares, fixed before either
input set is given, let us calculate that error exactly.

The point of the construction is to use **ordinary unweighted
differences of two independent sets**. It uses no per-edge
corrections. A common projective change and a restriction suffice.

## The test

Let $p$ be an odd prime, let $\chi$ be its quadratic character
and fix any generator $g$ of the group of squares. Write
$$
 L=(p-1)/2,\quad a=\lceil\sqrt L\rceil,\quad
 c=\lceil L/a\rceil,\quad e=ac-L .
$$
Use the two fixed progressions
$$
 S=\{g^i:0\le i<a\},\qquad T=\{g^{e-aj}:0\le j<c\}.
$$
For a set $D$ of distinct nonzero field elements, let $SD$ and
$TD$ denote the two sets of products. Call $D$ admissible when
both multiplication maps $S\times D$ and $T\times D$ are
injective. This can be tested by cardinalities alone.

**Exact identity.** For every admissible $D$ of size $M$,
$$
       2|SD\cap TD|=M^2+\left(\sum_{d\in D}\chi(d)\right)^2.          \tag{1}
$$
This holds simultaneously for every subset of $D$. The two
individual product sets have the largest possible cardinalities
$aM,cM$, whatever the signs may be.

**Transfer.** Fix $0<\epsilon\le1$ and
$0<\beta<\min(\epsilon,1/6)$. Put $m=\lceil p^\beta\rceil$.
For all sufficiently large $p$, every pair $A,B\subseteq\mathbb F_p$
of sizes at least $p^\epsilon$ admits disjoint $m$-sets $U,V$ with all $m^2$
differences distinct and $D=U-V$ admissible, satisfying
$$
 \left|\mathbb E_{A\times B}\chi(x-y)\right|
   \le \left|\mathbb E_{U\times V}\chi(u-v)\right|.                  \tag{2}
$$
Both sets are subsets of the images under a **single** inversion
$x\mapsto 1/(x-r)$. All constants in (1) and the construction
of the progressions are independent of the input sets.

Consequently it would suffice, for arbitrarily small fixed
$\beta>0$, to prove the one-sided upper bound
$$
       |S(U-V)\cap T(U-V)|\le \tfrac12 m^4+O(m^4p^{-\eta})             \tag{3}
$$
for all disjoint $m$-sets with the three maximal cardinalities
$m^2,am^2,cm^2$ and some $\eta=\eta(\beta)>0$. Conversely the
desired discrepancy saving gives (3) by (1). The intersection
bound is open.

## Counting the intersection

We have $0\le e<a$. The order of $g^a$ is $L/\gcd(a,L)$,
an integer at least $L/a$ and hence at least $c$. Thus all
the elements in each progression are distinct even when $a$
is not a unit modulo $L$.

The exponents of $s/t$ are $i+aj-e$. The mixed-radix codes
$i+aj$ run exactly once through $0,\ldots,ac-1$. Subtracting
$e$ gives the interval $[-e,L-1]$. Every square ratio occurs
once except the $e$ ratios with exponents $-e,\ldots,-1$,
which occur twice. All these repeated ratios lie in $S/S$ and
are different from one. None equals $d'/d$ for $d,d'\in D$
by injectivity on $S\times D$.

For each ordered pair $d,d'$ of equal sign there is exactly
one solution of $sd=td'$ in $S\times T$. Opposite signs have
none. Each common output determines both inputs uniquely by the
two injectivity conditions. Thus for $M_+,M_-$ the two sign
counts, the intersection size is $M_+^2+M_-^2$, giving (1).
In particular $S\cap T$ has exactly one element.

## Getting the three maximal cardinalities

Assume that both parent sets have at least $12m$ elements.
Orient the original mean to be nonnegative and put $n=4m$.
We first obtain disjoint $n$-subsets $X,Y$ with oriented
mean at least the original mean, even if $A,B$ overlap.

Choose a uniform $n$-subset $X$ of $A$. Give each eligible
column $y\in B\setminus X$ weight
$$
        w_y=\begin{cases}
         (|A|-1)/(|A|-n)& y\in A,\\
         1 & y\notin A.
        \end{cases}
$$
For any distinct parent pair $x,y$, the expectation of
$\mathbf1_{x\in X}\mathbf1_{y\notin X}w_y$ is $n/|A|$,
since conditional on $x\in X$ the second indicator has mean
$1/w_y$. Weight the choice of $X$ proportionally to its total
eligible column weight, then use the normalized column weights.
This makes the ordered pair uniform off the diagonal, whose
removal can only increase the oriented mean. Some $X$ therefore
attains that mean with its weighted columns. Each normalized
column weight is at most $2/(|B|-n)\le1/n$. The best $n$
eligible columns by oriented average do at least as well, by
moving weight onto the largest entries up to the cap $1/n$.
Use them as $Y$.

For a pole $r$ outside these labels put
$$
 d_{xy}(r)=\frac1{x-r}-\frac1{y-r}
          =\frac{y-x}{(x-r)(y-r)}.
$$
Declare a conflict between **distinct** ordered edges if their
ratio lies in
$$
                       F=(S/S)\cup(T/T).
$$
This also detects equal differences since $1\in F$. The two
progressions give $|F|\le 2a+2c$. For each fixed ratio and
each pair of distinct edges there are at most two possible
poles. After clearing denominators one has a nonzero polynomial
of degree at most two. Indeed proportional monic quadratics
have identical roots and disjointness of the sides then forces
the same ordered edge. The expected number of conflicts over
the pole is $O(m^4/\sqrt p)$.

We also want both signs of $\chi(x-r)$ to be well represented
on each side. For a finite set $H$ we have
$$
 \mathbb E_{r\in\mathbb F_p}
       \left(\sum_{x\in H}\chi(x-r)\right)^2
           = |H|-|H|^2/p.
$$
For distinct $x,y$ the cross sum is $-1$ by the substitution
$(x-r)/(y-r)$ off $r=y$. The diagonal sum is $p-1$.
Hence, except for $O(1/m)$ of the poles, both absolute sums
for $X,Y$ are at most $m$. Excluding the labels costs another
$O(m/p)$. We may therefore choose a balanced pole with
$O(m^4/\sqrt p)$ conflicts, by averaging over the remaining
positive fraction.

For each pole delete every row incident to any conflict.
For each **fixed** row there are $O(m^3)$ potential conflicts,
so its probability of deletion is $O(m^3/\sqrt p)=o(1)$.
Call a pole good if both sign sums have magnitude at most
$m$ and at most $m/4$ rows are deleted. By the preceding
estimates and Markov's inequality, a pole is good with
probability $1-o(1)$, and each prescribed row survives at
a good pole with probability $1-o(1)$, uniformly in that row.
Each surviving row sign class at a good pole has size at least
$5m/4$.

It is important that removing some rows need not cost any
bias. For each row $x$ let $z_x$ be its oriented mean over
$Y$ minus the oriented mean on $X\times Y$. Their sum is zero.
Suppose that at every good pole the best $m$ entries in each
surviving row sign class have negative sum. In a class of size
$N$, let $P$ denote the total positive mass, $Q$ the total
absolute negative mass and $j$ the number of positive entries.
Then $j<m$ and
$$
                  0>P-\frac{m-j}{N-j}Q
$$
because the top $m$ sum is at least this expression. Hence
$Q>(N/m)P\ge5P/4$. Add over both classes, restrict to good
poles and average. The expected surviving negative mass is at
most its original total, whereas the expected positive mass
is at least $1-o(1)$ times its original total. Since the two
original totals agree, this is impossible, including when they
both vanish.

Thus we can take $m$ surviving rows in a single sign class
without decreasing the oriented mean. Take the better of the
two column sign classes, then its best $m$ columns. Each
class has at least $3m/2$ members. On this block the formula
$$
                \chi(d_{xy}(r))=
     \chi(-1)\chi(x-r)\chi(y-r)\chi(x-y)
$$
changes every sign by the same fixed factor. Inversion gives
the required $U,V$. No conflict remains, and (2) follows.

## A linear test with one fixed comparison set

Here the second progression is independent even of the difference
set. There is also a useful choice of scale. Allow any integer
$2\le a<L$, retain $c=\lceil L/a\rceil$, $e=ac-L$, and set
$$
       S=\{g^i:0\le i<a\},\qquad
       T_*=\{g^{aj}:1\le j<c\}=T\setminus\{g^e\}.
$$
For disjoint $m$-sets $U,V$, maximize the following quantities
separately over all such sets,
$$
 \Delta_m=\max\left|\mathbb E_{U\times V}\chi(u-v)\right|,
 \qquad
 F_m=\max\left(\frac{2|S(U-V)\cap T_*|}{m^2}-1\right).
$$
Whenever $am^2=o(p)$ and $m$ grows, we have
$$
             \Delta_{4m}-O(am^2/p)\le F_m\le\Delta_m.               \tag{6}
$$
The lower error can be taken to be zero if $am^3=o(p)$.
Indeed in that range the no-loss row selection above applies
with $F=S/S$, by the fixed-row conflict bound $O(am^3/p)$.
The final dilation below then has no conflicts to discard.
In particular $a=\lceil\sqrt L\rceil$ gives a power error for
every $\beta<1/4$. For $m=\lceil p^\beta\rceil$ with any
$0<\beta<1/2$ one may even take $a=\lfloor p^{1-2\beta-\tau}\rfloor$
for $0<\tau<1-2\beta$. The comparison set then has size of
order $m^2p^\tau$ and the error is $O(p^{-\tau})$.

To see the upper bound, a nonsquare difference contributes
nothing. For a square difference $d$, the exponents of $Sd$
are a cyclic interval of length $a$, and those of $T_*$ have
cyclic gaps at least $a$. Thus each positive edge contributes
at most one point, even if different edges repeat a difference.

For the lower bound start with disjoint $4m$-sets attaining
$\Delta_{4m}$. Use the same pole selection with the conflict
set reduced to $S/S$. The number of conflicts is $O(am^4/p)$.
Choose the best sign block and restrict to $m$-sets by averaging
**before** removing any conflicts. The absolute mean is at least
$\Delta_{4m}$. Apply an additional common dilation $\lambda$
to make the mean nonnegative. We can at the same time ensure
$$
                     g^e\notin S\lambda(U-V)
$$
where $U,V$ here denote the sets before dilation. Indeed the
required square class has $L$ choices and at most $am^2<L$ are
forbidden. Thus every positive edge after dilation contributes
exactly one point to $T_*$ by the quotient covering property
of $S/T$. Distinct contributions can coincide only at an
$S/S$ conflict. Drop one edge per conflict **only for this
lower estimate** and count the resulting distinct points.
Restoring all edges cannot decrease the intersection. The
loss divided by $m^2$ is $O(am^2/p)$, as claimed.

The same observation gives a useful check on (1). For an
arbitrary set of nonzero differences, possibly failing either
injectivity condition, we always have
$$
 |SD\cap TD|\le M_+^2+M_-^2 .
$$
For a fixed $d'\in D$, the point $g^e d'$ accounts for the
diagonal. The interval $Sd'$ meets $Td'$ only in that point.
Every other $Sd$ of the same class meets $T_*d'$ in at most
one point. Sum over $d'$. Repeated occurrences of a difference
in a grid can only increase the corresponding pair-count bound.


## Making the entropy signal larger

Return to the balanced choice of the two progression lengths.

Use bits in this section. For uniform $X\in D$ independently
choose a tag and a multiplier $R$ uniformly from the **disjoint
union** of the two progression lists. Forget the tag. For
admissible $D$ with $b=M^{-1}\sum_{d\in D}\chi(d)$,
$$
 H(X\mid RX)=\log_2 M+H(R)-H(RX)
                   =\frac{M(1+b^2)-2}{a+c}.                         \tag{4}
$$
Each point of $SD\cap TD$ has two tagged explanations and each
other output has one. The tagged ambiguity is one bit at every
double point. At the $M$ points with the same input in both
explanations the tag is the only ambiguity. These correspond
to the unique element of $S\cap T$. Subtract their contribution
to obtain (4).

One can make this signal larger while retaining the **exact**
sign count. Choose $a\asymp\sqrt L$ coprime to $L$, and an
integer $k$ with $1\le k=o(\sqrt L)$. Such an $a$ exists for
all large $L$. For example take a prime from each of three
successive intervals $(n,2n]$ starting at $n=\lceil\sqrt L\rceil$
and doubling $n$, by Bertrand's postulate. At most one divides
$L$. Now use
$$
 c=\lceil kL/a\rceil,\quad e=ac-kL,\quad
 S=\{g^i:0\le i<ka\},\quad T=\{g^{e-aj}:0\le j<c\}.
$$
Both progressions have distinct entries. Partition the first
into $k$ consecutive blocks of length $a$. In block $v$ the
quotient exponents run through $[va-e,va+kL-1]$. Each square
occurs $k$ times plus the possible excess on $[va-e,va-1]$,
an empty interval if $e=0$. The excess exponents are all
nonzero of magnitude below $ka$, hence forbidden by $S/S$
for distinct inputs. On admissible sets this gives exactly
$$
  2|SD\cap TD|=k^2 M^2(1+b^2),\qquad
  H(X\mid RX)=\frac{k^2}{ka+c}\big(M(1+b^2)-2\big).                   \tag{5}
$$
Indeed $|S\cap T|=k^2$ and each same-sign input pair gives
$k^2$ common outputs. The lossless transfer (2) still holds whenever
$km^3/\sqrt p=o(1)$. Only the bound on $|F|$ changes, to $O(k\sqrt p)$.

### When a small fraction of missing edges is allowed

The same pole argument works when $km^2/\sqrt p=o(1)$ if
we allow an exceptional set of edges. Choose the balanced
pole as before, but remove no rows. Pass to the best sign
block and take $m$ labels per side. There are still only
$O(km^4/\sqrt p)$ conflicts on the entire grid. Delete one
edge per remaining conflict. The retained edges give an
admissible set of distinct differences and the sign average
changes by $O(km^2/\sqrt p)$. The retained edge law may
have dependent endpoints. This gives an exact formula for
the retained law at every $\beta<\min(\epsilon,1/4)$ with
$k=1$. With $k\asymp \sqrt p/(m^2 p^\tau)$ for any fixed
$0<\tau<1/2-2\beta$, the coefficient of $b^2$ in (5) is of
order $p^{-\tau}$ and the deleted fraction is $O(p^{-\tau})$.

## What the cover cannot force

There are genuine monochromatic rectangles satisfying all
three cardinality equalities on smaller sides. Take
$\ell=\lfloor(\log_2 p)/16\rfloor$ and choose $8\ell$ distinct
rows. At least $(p-8\ell)/2^{8\ell}$ outside columns have
the same sign vector on these rows. Choose $4\ell$ rows
of one sign and $4\ell$ such columns. For $k=1$ the expected
number of conflicts under inversion is $O(\ell^4/\sqrt p)=o(1)$.
Choose a balanced pole with none. On any fixed sign block at
that pole, take $\ell$ rows and $\ell$ columns. The transformed
differences are all of one sign, so the intersection has size
$\ell^4$ even with both multiplication maps injective. The
growth of both sides as powers of $p$ must be used in (3).

## Proof status

[PaleySquareCover.lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleySquareCover.lean)
checks slicing disjoint unions, the signed intersection identity
from the pair counts, and existence and uniqueness of mixed-radix
codes outside the repeated interval. The cyclic group application,
pole selection, estimates for the remaining labels, entropy formulas
and logarithmic example are written mathematics. No bound of
the form (3) for general polynomial-size sides is proved here.
