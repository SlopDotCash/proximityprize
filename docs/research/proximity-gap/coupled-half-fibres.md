# Difference ranks on paired half-fibres

At half rate and **549,453,955 agreements** every over-budget list on
the BLS scalar field has difference rank at least two on **at least
47 of the 128 fibres** of $X^{2^{23}}$. This strengthens the
[44-fibre bound](fibre-difference-rank.md). The argument allows any
centre, any ordering of any multiplicative coset and any positive
interleaving width. It is a written proof with a finite field computation.

Set $g=2^{22}$, $h=2g$, $n=256g$, $D=128g-1$, $A=131g+131$ and
$B=\lfloor p/2^{128}\rfloor=154095187621958656428822154526901524485$
for the BLS scalar prime $p$. Normalize to $\mu_n$ by scaling the variable.
Pack rows as coefficients in an indeterminate over the prime field, with
resulting coefficient field $F$. This preserves distinctness and joint hits.
All dimensions below use the packed polynomials of degree at most $D$.
Their restriction ranks are bounded above by the corresponding original
vector ranks, so the 47-fibre conclusion holds there too.

Let $V$ span the pairwise differences, $r=\dim_F V$, and let $R$ be its
rank over $F(X^h)$. Write $q$ for the number of fibres of rank at most
one and $z$ for those of rank zero, included in $q$. We prove

| Condition | Population at most |
|---|---:|
| $q\ge78$, outside a single rational line over $F(X^g)$ | 98993363740547951159109900174354978998 |
| $q\ge78$ and $q+z\ge82$, without exceptions | 127087769625448625860633526064761504594 |
| $V\subset H F(X^g)$ for some $H\ne0$, $r\le45$ | 104640366140954708233482780425842588831 |

For example, on at least 47 fibres **every affine line misses more
than 0.2%** of an overflowing list. Otherwise choose lines on 82 fibres
each missing at most 0.2%. Their common sublist has size greater than
$0.836 B$, exceeding the second bound.

## What remains

For $q\le77$ the 47-fibre conclusion already holds. If $q\ge78$,
overflow requires $R=2$ and $V\subset H F(X^g)$. Each original fibre
splits into two half-fibres labelled by $u,-u$ in $\mu_{256}$ under
$Y=X^g$. A **coupled pair** is a rank-one original fibre with both
half-fibres of nonzero rank. Let $d$ count such pairs and set
$s=128-r-q-z$. The table gives the largest $d$ left by the bounds.
A dash excludes the case.

| $r$ | $s=0$ | $s=1$ | $s=2$ | $s=3$ | $s=4$ |
|---:|---:|---:|---:|---:|---:|
| 46 | — | 2 | 3 | 4 | 5 |
| 47 | 2 | 4 | 5 | 6 | — |
| 48 | 4 | 5 | 6 | — | — |
| 49 | 5 | 7 | — | — | — |
| 50 | 7 | — | — | — | — |

Thus at least $q+z-d=128-r-s-d\ge71$ half-fibres vanish identically
on $V$. The structural conditions alone are possible. Take
$V=H F[Y]_{<50}$ with $H$ the monic locator of 78 half-fibres in
distinct original fibres and $g-1$ sites in a further half-fibre
of another original fibre. Then $\deg H+49g=D$ and
$(q,z,r,s,d)=(78,0,50,0,0)$. The population bound below still exceeds
$99B$ in this case. This example supplies no list with the requisite
hits. The unrestricted failure threshold remains open.

## Eliminating the other rational ranks

Use the [specialization and incidence inequalities](fibre-difference-rank.md).
For a nonsingleton,
$$
 R\le r\le64R-(R-1)q-z .
$$
At $q\ge78$ this leaves $1\le R\le5$. Always keep the whole affine
flat after imposing each hit, even if the surviving messages span less.
At dimension $i>0$, let $c$ count common zeros of the current
directions. Every active hit cuts dimension by one. Counting those
hits costs a factor $p(c)=(n-c)/(A-c)$, increasing in $c$.
The standard bound is $c\le D-h\lfloor(i-1)/R\rfloor$.

For $R\ge3$ write $i-1=aR+b$. If $b>0$ improve this to
$$
 c\le\left\lfloor q(D-(a+1)h)/(q-1)\right\rfloor.
$$
Divide out the common grid zeros. If the remaining degree cap
$E=D-c$ is at least $(a+1)h$ the claim follows directly. Otherwise
take a basis with distinct leading degrees. At most $R$ residues
modulo $h$ occur, since representatives of distinct residues are
rationally independent by leading terms. Each residue has at most
$a+1$ members, so two have $a+1$ each. Their lowest-degree members
have degree at most $E-ah$. On any of the $q$ fibres they are
proportional on surviving sites, hence a nonzero combination vanishes
there. Thus $qh-c\le q(E-ah)$ as required.

For $R=2$ let the rotations in $\mu_h$ preserving the ratio of a
rational basis have index $m$. This is independent of basis by
fractional linear transformation. Their fixed field is $F(X^{h/m})$
by grouping powers of $X$ modulo $h/m$. Thus $m$ is a power of two
at least two, and $m=2$ gives the exceptional line.

Suppose $m\ge m_0\ge4$ and a current flat still has rational rank two.
Its rational span is unchanged before division by the common zeros,
and this division preserves ratios. Generate the $F[X^h]$-module of
the divided directions by two polynomials $P,Q$ with distinct leading
residues. Indeed, whenever residues coincide subtract a scalar times
a power of $X^h$ times the smaller from the larger, discarding zeros.
This terminates by degree descent, and rational independence of
different residues leaves exactly two generators. Neither degree
exceeds $E$. The leading terms cannot cancel in module combinations,
so $i\le2+\lfloor(E-\deg P)/h\rfloor+\lfloor(E-\deg Q)/h\rfloor$.

Let $q_i,z_i$ be the current counts and $\ell=q_i-z_i$.
The sum of ranks $256-q_i-z_i$ drops at least once per cut, since the
chosen fibre loses one rank. Hence $\ell\le2q_i-q-r+i$.
Let $M$ be the mass in units of $h$ of surviving sites on the $\ell$
rank-one fibres and $C=c/h$. Then $M\ge q_i-C>0$.
Count ordered surviving pairs on each such fibre by rotation $\omega$.
For a rotation outside the stabilizer, their first sites are roots of
$P(\omega X)Q(X)-Q(\omega X)P(X)$ since module combinations preserve
proportionality there. Its degree is at most $(130-2C-i)h$.
Inside the stabilizer use $Mh$. Cauchy–Schwarz gives
$$
 M-\ell/4\le M^2/\ell\le M/m+(1-1/m)(130-2C-i).
$$
Using $q_i\ge q$ and $m\ge m_0$ yields
$$
 C\le130-i-q+\frac{m_0(q-r+i)}{4(m_0-1)}.
$$
Intersect with the standard cap, then take the maximum with
$D-(i-1)h$ in site units to cover rank-one descendants.

Multiplying the incidence factors verifies the first row, maximizing
over initial dimensions for rotations. It even excludes rank two
at $q\ge73$ for $m\ge4$ and $q\ge70$ for $m\ge8$, and rank four
at $q\ge75$. For rank one use
$O_i=\prod_{j<i}(128+2j)/(3+2j)$ by relaxing $A$ to $131g$.
All these estimates transfer to qualifying larger primes. The
exchange computation below is specific to BLS.

## Polynomial families on the finer quotient

On the exceptional line write the current directions as
$H(X)\mathcal P(Y)$, with $\dim\mathcal P=i$ and polynomial gcd one
in $\mathcal P$. Indeed clear the denominators of the rational ratios,
then remove the gcd. Bézout in $F[Y]$ expresses the resulting multiplier
as a polynomial combination of the directions, so it is polynomial.
Write $t-1$ for the maximum degree in $\mathcal P$. Then
$\deg H\le(129-t)g-1$, $t\le128$. A site is active exactly when
$H$ is nonzero there. The active mass $S$ in units of $g$ is at least
$127+t$. Incidence with this mass and at most $125$ units of misses
gives the basic bound $P_i=\binom{127+i}i/\binom{i+2}i$ by induction,
since $t\ge i$.

When rational rank over $F(X^h)$ is still two, use $q,z,s,d$ for
the current flat, now $s=128-i-q-z\ge0$. On each coupled pair
$P(u)=\lambda_u P(-u)$ for every $P\in\mathcal P$, with $\lambda_u\ne0$.
There are exactly $q+z-d$ entirely zero half-fibres. Hence
$$
 i+d\le t\le i+d+s.
$$
The upper bound follows from $\deg H\ge(q+z-d)g$. For the lower bound
write the even and odd parts as two rows over $F[Y^2]$. Their degree
limits (exclusive) sum to $t$ and their rational rank is two.
Evaluation at $u,-u$ is an invertible recombination of the rows at
$u^2$, so each coupled pair costs one dimension by the
[specialization inequality](fibre-difference-rank.md). Its interpolation
proof works with unequal row limits because multiplication by strictly
proper rational coefficients respects each row limit separately.

### Sampling without a median loss

For any integer $N\le S$ choose $N$ distinct active labels with
inclusion probabilities $Nw_j/S$, where $w_j$ is the active fraction
of label $j$. Such a distribution exists because vectors in the unit
cube summing to $N$ are convex combinations of incidence vectors
(split two fractional entries in opposite directions to an endpoint).
Choose a uniform active site per selected label. Subtract the affine
shift from the target and divide by $H$ there. For each message the
sampled hit count $x$ satisfies
$$
 \mathbb E x\ge N-125N/S\ge N-125,\qquad
 \mathbb E (x-(N-125)+1)_+\ge1 .
$$
Thus any uniform upper bound on the sum of these positive excesses
over messages bounds the population.

### All true hits in the exchange count

Consider degree below $j$ at $N$ distinct labels, $a=j+2$,
$e=N-a$, $D_*=4\binom e2$. For each message with $x\ge a$ hits
occupy all $(a-1)$-subsets containing at least $a-2$ true hits,
numbering
$$
 W(x)=\binom x{a-2}(N-x)+\binom x{a-1},\qquad w=W(a).
$$
Distinct messages sharing a column have exactly $a-3$ common hits
by the degree bound. With $x,y$ hits respectively, they share
$uv$ columns for $u=x-a+3$, $v=y-a+3$, by adding one private hit
from each to all common hits.

Fix the first message. Mark the common hits and any three private
hits on both sides, weighting each choice by $1/(v-2)$. For a fixed
first marking and outside pair of new hits, the removed triple has
a prescribed product by [the exchange identity and charge rule](exchanged-hits.md).
Indeed the difference is a scalar times the locator of the common hits.
For each removed triple the residual at one new hit fixes that scalar,
so the $v-2$ choices for the third new hit cancel the weight exactly.

The verifier computes at most eight charge units per nonantipodal
pair and product class. Each exchange receives at least two units by
the cited rule. New hits lie outside the entire first hit set. Hence
summing over neighbours,
$$
 \sum\binom u3\binom v3/(v-2)\le\binom xa4\binom{N-x}2,
 \qquad
 \sum uv\le36\binom{N-x}2\frac{\binom x{a-2}}{\binom a2}
 \le9D_* W(x)/w .
$$
Here $v-1\ge2$ and the last inequality is checked for every $x$ used.
Consequently column occupancies $m_C$ satisfy
$\sum m_C^2\le(1+9D_*/w)\sum m_C$. By Cauchy–Schwarz the sum of
$(x-a-r'+1)_+$ for any extra threshold $r'\ge0$ used below is at most
$$
 F(j,N,r')=\binom N{a-1}\frac{w+9D_*}{w^2}
 \max_{a+r'\le x\le N}\frac{(x-a-r'+1)w}{W(x)}.
$$
For a full family ($t=i$) sample $N=127+i$ and use
$F(i,N,0)$ intersected with $P_i$ for $i\ge20$, otherwise just $P_i$.
Call this bound $F_i$.

The finite calculation normalizes the outside pair by scaling and
swapping to $1,\zeta^b$ for $1\le b\le128$, $\zeta=7^{(p-1)/256}$
with $\zeta^{128}=-1$. For each triple of the other 254 labels it
groups the product of $(x-1)/(x-\zeta^b)$ by its low machine word.
Collisions only increase the upper bound. For $b<128$ it sums the
charges of [the same rule](exchanged-hits.md) in each group.
For $b=128$ it instead counts triples and verifies a maximum of at
most 252, used below. This suffices over the packed extension as all
products belong to the base field.

### Controlling nonfull families

At $i\ge3$ and $\delta=t-i>0$ at most one direction hyperplane
becomes full after gcd removal. Two distinct such hyperplanes
$G_j F[Y]_{<i-1}$ would span $\mathcal P$, so the factors are coprime
and their maximum degree is $\delta+1$. Their intersection has
dimension at most $\max(0,i-1-(\delta+1))<i-2$ by divisibility,
impossible. Only roots of that unique factor can select such a
hyperplane by evaluation, so these labels have mass at most $\delta+1$.

Initialize $U_0=M_0=1$. Let $U_i$ cover nonfull families and all
smaller dimensions, $M_i$ all families through $i$. For $i\ge3$ put
$$
 Q_i=\min\left(P_i,\max_{1\le\delta\le128-i}
 \frac{(127+i+\delta)U_{i-1}
 +(\delta+1)(M_{i-1}-U_{i-1})}{i+2+\delta}\right).
$$
This counts active hits using $S\ge127+i+\delta$ since the ratio
decreases with $S$. Use $Q_i=P_i$ for $i=1,2$ and set
$U_i=\max(Q_i,M_{i-1})$, $M_i=\max(U_i,F_i)$. This gives the
dimension-45 bound above.

## Using the coupled pairs

First suppose $s=0$, $36\le i\le50$, $1\le d\le9$.
Then $t=i+d$ and $\mathcal P$ is exactly the space cut out by the
$d$ pair equations, independent by interpolation on $2d$ labels.
Exactly $128+i+d$ labels are active. Sample $127+i+d$ of them, so
one is omitted. Put $b=1$ if that breaks a coupled pair, otherwise
$b=0$. Besides the $d-b$ complete pairs and the possible single
member of the broken pair there are $N=i+127-d+b$ ordinary labels.

Of the complete pairs suppose $v$ have incompatible targets. Each of
these admits at most one hit, with two choices of side. Each other
pair has either two hits or none. Partition the messages by which
$\ell$ compatible and $m$ incompatible pairs are hit, by the sides
hit and by the possible single hit $k'\in\{0,\ldots,b\}$.
In a nonempty class subtract a representative. The hit directions
vanish on both members of each selected pair, even if broken.
Divide by those $\ell+m+k'$ quadratic factors and transform the
ordinary targets accordingly. Ignoring the remaining miss conditions
gives a family of dimension $J=i-\ell-m-k'$ and degree below $J+E$,
with $E=d-\ell-m-k'$ remaining pair equations, again independent by
interpolation. Since $2\ell+m+k'$ hits were paid, the ordinary
threshold is $a=J+E+2+r'$ with $r'=m+k'$.

For $E=0$ bound the excess by $T(J,E,N,r')=F(J,N,r')$.
Otherwise count independent $J$-subsets among $x\ge a$ ordinary hits.

* For $E=1$ a subset fails independence exactly when its locator
  satisfies the remaining pair equation, by the degree cap.
  Within any $J+3$ hits the complementary triple then has prescribed
  product for the antipodal pair. At most 252 fail. Averaging gives
  $L(x)=\binom xJ(1-252/\binom{J+3}J)$ independent choices or more.
* For $E\ge2$ the first $J-E$ choices are independent by interpolation
  together with all $2E$ paired labels. After $j<J$ independent choices,
  their kernel has dimension $J-j$ and therefore at most $j+E$
  common roots by divisibility. At most $E$ additional choices are
  blocked at each remaining step. Multiplying the ordered counts and
  dividing by $J!$ gives at least
  $L(x)=\binom xJ\binom{x-J}E/\binom{x-J+E}E$.

The verifier checks $L(x)\ge(x-a+1)L(a)>0$. Each independent subset
determines at most one polynomial, so take $T=\binom NJ/L(a)$.
For each $b,v$ sum
$$
 \sum_{\ell=0}^{d-b-v}\sum_{m=0}^v\sum_{k'=0}^b
 \binom{d-b-v}\ell\binom vm2^m T(J,E,N,m+k').
$$
The maximum over $b,v$ bounds the original population by sampling.

### Recursion with slack

Compute bounds $C(i,s,d)$ on the whole flat. Use one at dimension
zero and $F_i$ when $s=d=0$. For any active cut let $b=1$ on a
coupled pair, zero otherwise. A child of rational rank one costs
$O_{i-1}$. For rank two it has
$$
 0\le s'\le s,\qquad |d'-(d-b)|\le s-s'.
$$
Indeed the selected label becomes zero and the selected original
fibre loses exactly one rank. This destroys its coupling if present
and cannot create one. On any other fibre changing coupling requires
a rank loss, since equal-dimensional nested restrictions coincide.
The sum of additional rank losses is $s-s'$.

Let $C_b$ be the maximum of $O_{i-1}$ and all allowed child bounds
$C(i-1,s',d')$. The coupled mass is at most $2d$ and $S\ge127+i+d$.
Counting active hits thus gives
$$
 C(i,s,d)\le
 \frac{(127+i-d)C_0+2d\max(C_0,C_1)}{i+2+d}.
$$
Omit the second term at $d=0$. Intersect with $M_i$ and the direct
bound where available. For $q\ge78$ one has $i+s\le50$ initially.
If $q+z\ge82$ then $i+s\le46$, so after the dimension-45 test only
$i=46,s=0$ requires checking. The maximum over all $0\le d\le82$
gives the second population bound. The remaining rows above follow
by testing $0\le d\le128-i-s$.

Run [the verifier](../../../scripts/probes/fourth_order_lists/coupled_half_fibres.py)
from the repository root with Python 3.10+, a C++17 compiler and GMP
including its C++ headers. It compiles the field loop in a temporary
directory and uses exact fractions for the recurrence.

    python3 -B scripts/probes/fourth_order_lists/coupled_half_fibres.py
