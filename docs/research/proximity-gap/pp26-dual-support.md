# Dual supports on a common parameter line

Write
$$
 n=2^{30},\quad D=536870911,\quad A=549453955,\quad
 e=524287869,\quad g=A-D=12583044,\quad
 B=154095187621958656428822154526901524485.
$$

**Theorem (written proof with exact arithmetic).** On any injective grid
of length $n$ in characteristic zero or greater than $n$, mark $A$ hits
on a single word for each of $M>B$ distinct messages of degree at most
$D$. Let the affine dimensions of messages and monic complementary
locators be $r,s$, with $r+s=133$. Assume the two polynomial spaces
have the **same ratio field**. Write $d,c$ for the intrinsic message
and locator degrees in that field, and
$$
                  k=d-r+1,\qquad w=c-s .
$$
Then
$$
            k\ge4,\qquad k\ge5\quad\text{if }65\le r\le68.     \tag{1}
$$

The bounds include every marking, even when a label has extra unmarked
agreements. For finite positive width first pack rows with powers of a
transcendental. The ratio fields and degrees refer to the packed scalar
spaces. A drop in message dimension at this step is impossible by the
[sum-132 exclusion](pp26-sandwich.md).

The argument uses two complementary counts. On the true errors of a
label, the locator evaluations give a graph measuring lost dimensions
of quadratic products. A large clique forces many linear constraints
on the locator series to be supported on a small set. That same set
limits the other labels with high losses. We count those labels by
their actual hits, with a higher multiplier degree for every extra hit.
A separate population accounts for all messages in one large complete
polynomial subspace.

## 1. Setup and the two ambient dimensions

Suppose first $k\le3$, or $k=4$ at one of the four indicated splits.
Extend the constants freely and work on the common parameter line.
The [degreewise contraction](pp26-sandwich.md) and
[cubic multiplier bound](cubic-locator-quotient.md) give
$$
 61\le r\le72,\quad w\ge9,\qquad
 \dim(VP_3)\ge s+13,                                         \tag{2}
$$
where $P_t$ denotes the polynomials of degree at most $t$ and $V$
is the normalized locator series, of dimension $s+1$ in $P_c$.
The last inequality uses the **actual** dimension of products with
cubics. Expressing the parameter in a different projective chart acts
invertibly on binary forms and on their products, so (2) is unchanged.

By [common-agreement descent](common-agreement-quotient.md), writing
$h$ for the parameter height and $L=\lceil g/h\rceil$, the entire list
descends to $d+c+L$ sites, with at least $d+L$ hits apiece. Here
$L\ge2$ by $h\le e/s<g$. At each retained site, nonvanishing of the
normalized locator $Q_i$ implies a hit for its message $p_i$. We keep
these original degree-$c$ locators even if some of their roots are
outside the retained grid. The normalized translated message span
$U\subset P_d$ has dimension $r$.

If $L\ge3$, keep $d+c+3$ sites. Quadratic multiples of the error
rows lie in dimension at most $d+6$ from $P_{d+2}$ and three received
word multiples. On the support of any other locator there are at
least three actual errors, by the degree bound on message differences.
Thus [subspace separation](shared-locator-rank.md) gives
$$
             M\binom{s+2}{2}\le\binom{s+d+5}s=\binom{137+k}s.
$$
The right side is too small throughout the indicated splits.
Consequently $h\ge g/2=6291522$, so $ch\le e$ gives $c\le83$, or $w\le r-50$.

From now on the quotient grid $\Omega$ has $N=d+c+2$ sites and word
$y$. Let $E_i$ be the **actual** error set, with
$$
        |E_i|=c-j_i,\qquad |\Omega\setminus E_i|=d+j_i+2 .
$$
In particular $E_i$ consists of roots of $Q_i$. Rescale the $Q_i$
to be monic in a chart with infinity away from their roots and the
grid. A label with $j_i>0$ need not have all its locator roots in
$\Omega$.

For $0\le j\le5$ define
$$
 P(j)=\left\lfloor\binom{134+w}r\big/\binom{r+j+1}r\right\rfloor .
                                                               \tag{3}
$$
There are at most $P(j)$ labels with $j_i\ge j$. Indeed pad each true
error set in that sublist to size $c-j$, form its new locator, and
multiply by polynomials of degree at most $j+1$. The product dimension
per label is $j+2$ in an ambient space of dimension at most $c+2$.
Every crossing has at least $j+2$ sites before multiplication. The
opposite error rows lie in dimension at most $r+1$, proving (3) by
subspace separation. The same bound is immediate for a singleton.
Set aside $j_i\ge5$ at cost $P(5)$.

## 2. Products on the message side

For $T\subseteq\Omega$ let $W(T)$ be the entire subspace of $P_d$
vanishing on $T$. Among sets $T$ contained in some label's true hits
and satisfying $W(T)\subseteq U$, choose one maximizing $\dim W(T)$.
If the maximum is at most $r/2$, put $a=\lfloor r/2\rfloor$ and
take the fixed population empty. Otherwise write the maximum as
$r-a$ and place every label hitting all of this $T$ in the fixed
population. The [maximal support lemma](pp26-maximal-support.md)
gives the following two facts.
* The fixed population has size at most
  $F(a)=\lfloor\binom{135-a}s/(s+1)\rfloor$. Differences there are
  multiples of a fixed vanisher times polynomials of degree at most
  $r-a-1$, so the linear multiples of error rows have ambient
  dimension at most $r-a+3$.
* For a remaining label, any $T'$ in its true hits with
  $W(T')\subseteq U$ has dimension at most $a$ in the sense that
  $\dim W(T')\le a$. Otherwise $W(T)+W(T')=W(T\cap T')\subseteq U$
  by the dimension formula, forcing $T\subseteq T'$ by maximality.

Here $2\le a\le\lfloor r/2\rfloor$. Indeed if $a\le1$, the complete
subspace of dimension $r-a$ gives $\dim(UP_1)\le r+a+1$, by adding
at most two dimensions for each remaining generator. Applying linear
multipliers to all error rows then gives
$M(s+1)\le\binom{135+a}s$, impossible in every split.

In everything below exclude the fixed population and the tail $j_i\ge5$.
For $0\le j\le4$ set
$$
 \begin{split}
 R_0(a)&=\binom{r+2}2-\lfloor r(a+1)/2\rfloor,\\
 R_j(a)&=\binom{r+j+2}{j+2}
       -\left\lfloor\frac{a}{j+2}\binom{r+k+j+1}{j+1}\right\rfloor
                                      \quad(j>0),\\
 C_j(z)&=\left\lfloor\binom{135+w-z}r\big/R_j(a)\right\rfloor .
 \end{split}                                                  \tag{4}
$$
There are at most $C_j(z)$ labels with $j_i=j$ all making errors on
one specified $z$-set. Also, irrespective of $j_i$, at most $C_0(z)$
remaining labels have their **original** $Q_i$ vanish on a specified
$z$-set.

Here are details of the higher-degree product argument. For vectors
of rank $r$ indexed by sites, assume deleting any $m-2$ sites leaves
full rank and an $m-1$ deletion loses at most one. Assume there are
at least $m-1$ sites. Give the sites linear forms in $m$ variables
with any at most $m$ independent. Products indexed by bases span
at least
$$
        \binom{r+m-1}{m-1}
       -\#\{\text{rank-losing deletions of size }m-1\}         \tag{5}
$$
dimensions. More precisely, assume every deletion of at most $m-2$
sites preserves rank. For $m=1$ the only size-zero deletion preserves
rank, and any basis gives a nonzero product of forms in one variable.
Rank zero is immediate in every dimension, using the empty product.
Zero vectors among the indexed vectors are allowed. They never occur
in a basis.

Induct on $r+m$. At positive rank and $m\ge2$ choose a site $x$
with nonzero vector. Contract that vector, retaining its zero image
as a loop at $x$ so that the site count is unchanged. Rank drops by
one. For a deletion not involving $x$ the rank loss is unchanged,
since the surviving span includes the contracted vector. A deletion
of at most $m-1$ sites including $x$ loses no rank in the contraction,
since adding $x$ back gives a full span before contraction. Thus the
first contribution, from contraction bases multiplied by the form
at $x$, loses only the deficient sets not containing $x$. Every
contraction basis lifts with $x$ to a basis before contraction.

Modulo the form at $x$, bases avoiding $x$ give the second contribution.
For $m=2$ a coloop can occur in this induction.
If $x$ is a coloop, the single deficient set $\{x\}$ already
pays for the missing one-dimensional second contribution. Otherwise a
basis avoiding $x$ gives a nonzero product in one variable. For $m>2$,
deleting $x$ leaves rank $r$ and the site count is sufficient for the
induction in $m-1$ variables. Every at most $m-1$ of the other forms
are independent modulo the form at $x$. The deficient sets for this
induction correspond to the original deficient sets containing $x$,
with $x$ removed. Adding the two contributions proves (5) by Pascal's
identity.

For each label use the $d+j+2$ true hits and the evaluation vectors
of $U$. Take $m=j+3$. The degree bound gives the deletion assumptions.
Fix any $j+1$ sites $A_0$ and let $X$ be the other sites whose addition
produces a deficient deletion. For each $x\in X$ there is a polynomial
in $U$ supported on $A_0\cup\{x\}$ on these hits and nonzero at $x$.
These $|X|$ members are independent. The full vanishing space on the
complement of $A_0\cup X$ has dimension $|X|$, so lies in $U$.
Thus $|X|\le a$. Counting each deficient deletion $j+2$ times gives
(4) for $j>0$. For $j=0$ the deficient pairs form disjoint cliques,
by cancellation along two incident edges. A clique of size $x+1$
contributes $x$ independent tree vectors giving a complete vanishing
space of dimension $x\le a$. These dimensions sum to at most $r$ by
disjoint supports, giving the sharper loss $r(a+1)/2$.

Multiply the monic vanisher of the true errors by $P_{j+2}$. Products
of coordinate functions indexed by evaluation bases distinguish the
labels, since a difference of two messages is nonzero somewhere on
every such basis. Their restrictions at the target are precisely
the basis products of multiplier evaluations up to nonzero scalars.
All locator multiples lie in degree at most $c+2$ and vanish on the
common $z$-set. The dimension count (5) in this ambient space proves
the first assertion of (4). For the second assertion use the original
$Q_i$ and quadratic multiples, choosing just $d+2$ of the sites where
$Q_i\ne0$. These sites are hits, so the same complete-subspace
argument still applies, including across different $j_i$.

## 3. A second product count on the true errors

Write $b_i=\dim(V|_{E_i})\le s$ since $Q_i$ vanishes there. Choose
a matrix $D_i$ with row space the orthogonal complement of $V|_{E_i}$
in the coordinate space on $E_i$. Every column is nonzero. In fact
the row with entries
$$
             \frac{y(x)-p_i(x)}{Z'(x)}\qquad(x\in E_i)
$$
belongs to this row space, where $Z$ is the quotient grid vanisher.
Pair it with any $Q_j$. The sum equals the corresponding sum on the
whole grid for $(p_j-p_i)Q_j$, a polynomial of degree at most
$d+c=N-2$. It vanishes by the leading coefficient in Lagrange
interpolation. This argument uses all the marked locators, even
those whose roots include unmarked agreements.

Partition the columns of $D_i$ into parallel classes. A class of
size $x+1$ contributes parameter $x$. Let $x_i$ be the largest
parameter, and put
$$
            H_i=\sum_{\rm classes}T(x),\qquad T(x)=x(x+1)/2 .
$$
Two-site deletions in the evaluations of $V$ lose one rank exactly
at the parallel pairs. Indeed the drop is the dimension of the
evaluated code supported on the deleted sites, the nullity of the
corresponding columns of $D_i$. No single deletion loses rank.

Use quadratic multiples of the error rows, of dimension three per
target and ambient dimension at most $d+6$. These are genuine
three-dimensional spaces since $|E_i|=c-j_i\ge3$. For any basis
of the evaluations of $V$ on $E_i$, the coordinate product vanishes
on the multiples of every other error row. Indeed $Q_j$ is nonzero
somewhere on $E_i$ when $j\ne i$, by the crossed support bound, so
it is nonzero on some basis coordinate. There the other error row
vanishes. To reach degree $s$ when $b_i<s$, add an independent direct
summand of rank $s-b_i$ represented by $s-b_i+2$ generic vectors,
with fresh distinct sites for their quadratic evaluation forms.
This summand has no one- or two-deletion losses. Each basis of the
direct sum consists of an old basis and a new basis. Extend the new
forms arbitrarily from the target's quadratic space to the ambient
space. The old factors still ensure vanishing on every other label.
Thus (5) with $m=3$, now at rank $s$, gives
$$
               \sum_i\left(\binom{s+2}2-H_i\right)
                         \le\binom{137+k}s .                  \tag{6}
$$
The sum is over all remaining labels. There is no assumption
$b_i=s$ and no demand that actual errors equal locator roots.

### Expansion limits the concentration of parallel columns

For $T_0\subseteq\Omega$ of size $t\le c+1$ write
$$
 \beta(T_0)=\dim(V|_{T_0}),\quad
 \ell(T_0)=t-\beta(T_0),\qquad
 \mu(u)=\max\{0,\lceil(9-u)/3\rceil\}.
$$
The space of coefficient relations supported there embeds, by
evaluation, in the $w$-dimensional annihilator $V^\perp\subset P_c^*$.
The embedding is injective by interpolation. Its image is precisely
$V^\perp\cap\langle{\rm ev}_x:x\in T_0\rangle$ and has dimension
$\ell(T_0)$. On the other hand $VP_3$ restricts to dimension at most
$4\beta(T_0)$ there. The ambient vanishing space has dimension
$c+4-t$. By (2),
$$
     s+13\le c+4-t+4\beta(T_0),\qquad
     \beta(T_0)\ge\mu(w-\ell(T_0)).                            \tag{7}
$$

Take $p=1$ or $2$ parallel classes with parameter sum $x$ at label
$i$. Delete these classes from $E_i$ to obtain $T_0$. Their columns
have nullity $x$, so
$$
 \beta(T_0)=b_i-x,\qquad
 \ell(T_0)=w- j_i-p+(s-b_i).
$$
Consequently $x\le s-\mu(j_i+p)$. Also the sum of all parameters is
at most $b_i\le s$, by disjoint support. These assertions apply to
singletons too.

Let $L(s,u,j)$ be the maximum loss allowed by these three restrictions
and by largest parameter at most $u$. Include the zero loss case.
For each possible largest parameter $x$ from 1 to
$\min(u,s-\mu(j+1))$, put
$$
 v=\min(x,s-\mu(j+2)-x),\quad R=s-x .
$$
The candidate loss is $T(x)$ if $v\le0$, and otherwise
$$
          T(x)+\lfloor R/v\rfloor T(v)+T(R\bmod v).
$$
Take the maximum. This bounds the actual loss, since every further
part is at most $v$ and filling the largest allowed parts first
maximizes the convex sum. In particular $H_i\le L(s,u,j)$ if
$x_i\le u$ and $j_i=j$. The bound is nondecreasing in $j$.

## 4. One chosen error set limits all large classes

Set $H=\lfloor(c-2)/2\rfloor$. For each remaining label choose a
largest parallel class and denote its complement in $E_i$ by $T_i$.
Thus $|T_i|=c-j_i-1-x_i$. Put
$$
 \ell_i=\ell(T_i)=w-1-j_i+(s-b_i),\quad
 \delta_i=w-1-\ell_i=j_i-(s-b_i).
$$
We have $0\le\delta_i\le j_i$: $V\cap P_c(-E_i)$ has dimension at
most $j_i+1$ by the degree bound, so $s-b_i\le j_i$.

If any $x_i\ge H$, choose among these labels one minimizing
$\delta_i$ and write
$$
 T_* = T_i,\qquad \ell=\ell_i,\qquad b=\beta(T_*),\qquad t=\ell+b .
$$
The numerical ranges are
$$
          w-5\le\ell\le w-1,\qquad
          \max(1,\mu(w-\ell))\le b\le s-H.                    \tag{8}
$$
Indeed $V$ is base-point-free, $\ell>0$, and (7) applies. On $T_*$
let $C_*$ be the $\ell$-dimensional code of coefficient relations
annihilating the restricted $V$, and let $W=C_*^\perp=V|_{T_*}$.
Both have full support. For $W$ this follows by base-point-freeness.
For $C_*$ take any column outside the chosen parallel class of
$D_i$. Some linear combination of rows vanishes on the entire class
but not at that column, and its restriction is in $C_*$.

Use either pair
$$
       (K,J)=(H,w-\ell-1)\quad\text{or}\quad
       (K,J)=(\max(2,t-2),0).                                \tag{9}
$$
For every label with $x_i\ge K$ we have $j_i\ge J$ and
$|T_i\cup T_*|\le c+1$. The first choice uses minimality of the
selected $\delta_i$ and $2(c-H-1)\le c+1$. The second uses
$|T_i|\le c-K-1$.

Now the coefficient relations on $T_*$ and $T_i$ meet in dimension
at least $\ell+\ell_i-w$ inside $V^\perp$. Interpolation on their
union ensures every relation in the intersection is supported on
$T_i\cap T_*$. Thus the column rank on $T_*\setminus T_i$ of a
generator matrix for $C_*$ is at most $w-\ell_i\le j_i+1$.
This is the link between different labels.

### Counting the possible omitted sets by their rank

Fix $j=j_i\ge J$ and let $h_0=\min(\ell,j+1)$. Extend the omitted
columns $T_*\setminus T_i$ to a rank-$h_0$ flat $F$ of $C_*$,
meaning all columns in their enlarged linear span. Then
$Z_0=T_*\setminus F\subseteq T_i$ consists of actual errors.
Write $f=|F|$, $z=t-f$. The dimension of relations supported on
$Z_0$ is $\ell-h_0$, so (7) gives
$$
            z\ge\ell-h_0+\mu(w-\ell+h_0).                    \tag{10}
$$

First set aside all labels with original $Q_i$ vanishing on $T_*$,
at total cost at most $C_0(t)$ by (4). For the rest, the nonzero
restriction of $Q_i$ belongs to $W$ and is supported on $F$. In
particular $f>h_0$.

Here is a weighted bound which avoids charging every $h_0$-subset
separately. Let $W_0\subseteq W$ be the span of all subspaces of $W$
supported in rank-$h_0$ flats. On such an $F$ the subspace has
dimension $f-h_0$. It is generated by dependencies on at most $h_0+1$
columns, by taking a column basis of $F$ and expressing each other
column in it. Therefore
$$
           \dim W_0\le p:=b-{\bf1}_{b(h_0+1)<t}.              \tag{11}
$$
Indeed if $W_0=W$ a basis of $b$ such dependencies must cover $T_*$
since $W$ has full support.

If $W_0=0$ there are no remaining labels of this type. Otherwise
take an information set of $\dim W_0$ sites, meaning the projection
of $W_0$ onto those sites is injective. Choose a uniform site of
that set first, then scan the other sites in random order, keeping
columns increasing the current rank until rank $h_0$ is reached.
Output the flat spanned by the selected columns. All first columns
are nonzero by full support of $C_*$.

For any candidate $F$ with $f>h_0$ its intersection with the
information set contains at least $f-h_0$ sites, since the supported
subspace must inject there. Given any of those sites first, extend
its column to a basis of $F$. If the other $h_0-1$ basis elements
precede all $z$ outside sites, the output is $F$, regardless of the
order of the remaining sites in $F$. Thus
$$
       \Pr(F)\ge \frac{f-h_0}{p\binom{z+h_0-1}{h_0-1}}.       \tag{12}
$$
This is one probability distribution for all the different flat
sizes. For arbitrary nonnegative prices $m(f)$ the sum of prices
over these flats is bounded by the maximum of
$p\binom{z+h_0-1}{h_0-1}m(f)/(f-h_0)$, by summing the probabilities.
The bound uses no sampling.

## 5. Combining the two counts

Keep $K,J$ fixed as in (9). Put
$$
 \begin{split}
 L_*&=L(s,K-1,3),\qquad D_*=\binom{s+2}2-L_*,\\
 B_*&=\binom{137+k}s+
       \left(L(s,K-1,4)-L_*\right)P(4).
 \end{split}                                                  \tag{13}
$$
In the absence of any chosen $T_*$ use $K=H$. All $D_*$ in the
calculation are positive.

For labels with $x_i<K$ each term of (6) is at least $D_*$ when
$j_i\le3$. The additional amount in $B_*$ covers the loss for
$j_i=4$ by (3). Thus, if $M'$ counts the remaining labels, (6)
implies
$$
      D_* M'\le B_*+\sum_{x_i\ge K}(H_i-L_*)_+.              \tag{14}
$$
Every summand on the right is at most $D_*$ by (6)'s nonnegative
individual contributions, also immediate from $\sum x\le s$.
If all $x_i<H$, this already gives $M'\le\lfloor B_*/D_*\rfloor$.

Otherwise, for the labels of level $j$ assigned to a flat $F$ in
Section 4, the price of all their summands together is at most
$$
             C_j(z)\left(L(s,c-j-1-z,j)-L_*\right)_+ .
$$
Indeed all of them err at the same $z$ sites, and
$x_i=c-j-1-|T_i|\le c-j-1-z$. By (12) their **total** over all
flats is at most the integer
$$
 A_j=\max_f\left\lfloor
   \frac{p\binom{z+h_0-1}{h_0-1} C_j(z)
             \left(L(s,c-j-1-z,j)-L_*\right)_+}{f-h_0}
                    \right\rfloor,                            \tag{15}
$$
where $h_0<f\le t$, $z=t-f$ must satisfy (10), and an empty
maximum is zero. Assign each label just one admissible flat.
This calculation concerns labels for which $Q_i$ is nonzero
somewhere on $T_*$.

There are also at most $C_j(0)$ remaining labels of level $j$,
and at most $P(j)$ at levels $j$ and above. Consequently the
nonvanishing labels' excess sum in (14) is at most $A'_J$ from
$$
 A'_5=0,\qquad
 A'_j=\min\left(D_*P(j),\ A'_{j+1}+\min(A_j,D_* C_j(0))\right)
                 \quad (j=4,\ldots,J).                       \tag{16}
$$
For the labels with $Q_i$ zero throughout $T_*$ use $C_0(t)$.
Alternatively count **all** labels with $x_i\ge K$ by $P(J)$.
This gives the bound
$$
 M'\le \min\left(
   \left\lfloor\frac{B_*+A'_J}{D_*}\right\rfloor+C_0(t),\
   \left\lfloor\frac{B_*}{D_*}\right\rfloor+P(J)\right).        \tag{17}
$$
Take the smaller bound over the two choices (9), since both refer to
the same $M'$ and the same initial $T_*$. Finally maximize over (8)
and the no-large-class case, and add $F(a)+P(5)$ to recover $M$.
This uses only upper bounds, so charging a label twice in the two
discarded populations is harmless.

The comparison loops over $9\le w\le r-50$. The ranges
$[2,2],[3,6],[7,12],[13,\lfloor r/2\rfloor]$ cover all $a$.
For a range use its smaller endpoint for $F(a)$ and the larger for
the $R_j(a)$ in (4). The former is decreasing and all the latter are
nonincreasing. For $k\le3$ use $k=3$ throughout, since lowering $k$
only reduces the numerator in (6) and the losses in (4).
The verifier checks every denominator and the following strict
maxima.

| Message codimension | Splits | Largest population bound |
|---|---|---:|
| $k\le3$ | $61\le r\le72$ | 108982728866675380672102408485111675691 |
| $k=4$ | $r=65$ | 153932084304176653318056895611505913233 |
| $k=4$ | $r=66$ | 150229175448624370980572717573276706712 |
| $k=4$ | $r=67$ | 150764521038739145801309420210790414375 |
| $k=4$ | $r=68$ | 148578428298873892498237787357561236280 |

Every entry is strictly below $B$, proving (1). The smallest margin
is $163103317782003110765258915395611252$, at $r=65,w=15$.

## 6. Consequence for the original list and scope of verification

The bounds assemble to give
$$
                  M>B\quad\Longrightarrow\quad r+s\ge134 .
$$
Indeed [degreewise contraction](pp26-sandwich.md) excludes smaller
sums through 132, and the [two-field argument](pp26-distinctfields.md)
forces equal ratio fields at 133. The [secant gain](pp26-secantgain.md)
with [cubic multipliers](cubic-locator-quotient.md) excludes all
$k\ge5$ and leaves $k=4$ only for $r=66,67$. Equation (1) excludes
these last two cases and all smaller $k$. None of the inputs to the
dual argument uses the secant gain. As above, the conclusion applies
for every marking and at every positive finite width. This is a
necessary condition on dimensions. There is no upper bound here on
the dimensions of arbitrary candidate lists, and the unrestricted
first failure remains open.

Run the checks from the repository root.

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeDualSupport.lean
python3 -B scripts/probes/probe_pp26_dual_support.py
~~~

[PrizeDualSupport.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeDualSupport.lean)
checks the omitted-coordinate rank comparison from a common annihilator,
the cubic dimension implication, the joint loss inequality, and the
conversion of a common finite counting measure to a weighted price.
It also checks the height endpoint including equality and both
preliminary binomial comparisons. These results use only propext,
Classical.choice and Quot.sound. The interpolation and geometry, the
construction of the probability measure, and the application to
the original list are written proofs.

The [standalone integer verifier](../../../scripts/probes/probe_pp26_dual_support.py)
checks 544 parameter cells, 70,512 choices of a designated relation
space and 7,709,264 terms of the flat price. It also checks all 34,656
outcomes in 49 finite probability distributions, 90 direct product
ranks with 3,748 deletions, and three four-label lists with two
locator roots outside the quotient grid. These lists exercise the
case $b_i<s$ and the direct summand in (6). The finite examples are
regressions. They supply no characteristic-transfer assumption.
The population table uses exact integer computation outside Lean.
