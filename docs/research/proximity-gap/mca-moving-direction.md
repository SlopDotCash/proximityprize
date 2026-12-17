# Why the direction has to move

Can the polynomial relation in the [repeated-sum theorem](mca-repeated-sums.md)
always be replaced by a low-degree **constant** direction when almost
all sums repeat? The answer is no, even one degree beyond the constant
cofactor case. There is a family at every sponsor rate with an actual
moving linear factor, and its underlying scalar list can be exhibited
directly. It uses a reflection about two points outside the grid.

## Statement

Take a smooth domain of size $n=2^{30}$ over $2^{254}\le q<2^{256}$.
Write $h=512,1024,2048,4096$ at rates $1/2,1/4,1/8,1/16$ respectively
and $m=n/h$. Thus $k=256m$. There is a pair of rows with the following
properties.

* At $k+3m-1$ agreements it has $2^{130}$ selected distinct bad labels.
  Less than a $2^{-30}$ fraction of the unordered pairs of distinct
  labels have a unique sum of agreement indicators.
* The common degree is $d=3m+1$ and the cofactor degree in the
  repeated-sum theorem is $g=1$. Every constant direction, including
  over the algebraic closure, has degree at least $d-1$. Equality is
  achieved.
* A combination with polynomial coefficients of degree **two** agrees
  everywhere with a linear polynomial.

These agreement counts are for testing the inverse theorem. They
do not improve the known upper bounds on the first failing error count.

## Two fixed points at the cost of one phase

Scale to $\mu_n$ and put $Y=X^m$. Choose $\alpha$ of order $2h$ and
$\zeta=\alpha^2$ of order $h$. The reflection
$y\mapsto\alpha^2/y$ permutes $\mu_h$ and has fixed points $\pm\alpha$
outside it. For $0\le i<144$ take the pair
$$
                       \{\zeta^{2i},\zeta^{1-2i}\}.
$$
These pairs are disjoint, since the two index parities differ and
$144\le h/2$. Take one element of each pair and include 114 fixed
unused power values, forming a set $T$ of size 258. Also reserve
one other unused power value for padding. There are enough values
since $288+114+1\le512$.

Let $P_T(Y)=\prod_{y\in T}(Y-y)$. Switching $y$ to $\alpha^2/y$
multiplies its values at $\alpha,-\alpha,0$ respectively by
$$
                        -\alpha/y,\quad \alpha/y,\quad
                        (\alpha/y)^2 .
$$
These identities follow by dividing the corresponding linear factors.
Relative to the all-even choice, the entire triple of evaluations
is therefore determined by the product of the $\alpha/y$ for
switched pairs and by the parity of the number of switches.
The product belongs to $\mu_{2h}$. Its exponent in base $\alpha$
already gives that parity, since each $\alpha/y$ has odd exponent.
There are at most $2h$ classes. Some class has at least
$2^{144}/(2h)\ge 2^{131}$ masks with all three values fixed.

Let $B$ of degree at most two interpolate those three nonzero values.
Then every $P_T$ has remainder $B$ modulo $Y(Y^2-\alpha^2)$.
Write $H$ for the vanisher of $m-1$ sites in the reserved fiber and
put
$$
 D_0=Y(Y^2-\alpha^2),\quad A_0=H B(Y),\quad
 L_T=H P_T(Y),\quad F_T=(A_0-L_T)/D_0,\quad w=A_0/D_0.
$$
In the variable $X$, $D_0$ has degree $3m$ and is coprime to $A_0$
and to the grid vanisher. The polynomial $F_T$ has degree $k-1$.
It agrees with $w$ exactly on the $258m+m-1=k+3m-1$ roots of $L_T$.

## A different divided difference

Choose $z$ off the grid and away from the zeros of $D_0$. Use
$$
 u=\frac{w-w(z)}{X-z},\qquad v=w+\frac{1}{X-z},\qquad
 t_T=w(z)-F_T(z)=\frac{L_T(z)}{D_0(z)}.
$$
The expression
$$
                   f_T=t_T F_T+\frac{F_T-F_T(z)}{X-z}
$$
is a message. With $D=(X-z)D_0$ we obtain the exact identity
$$
                D(u+t_Tv-f_T)=L_T\bigl(1+t_T(X-z)\bigr).
$$
This is the moving cofactor. On the marked sites $v$ agrees with
$F_T+1/(X-z)$. A degree-below-$k$ explanation there would give a
polynomial identity after clearing $X-z$, which fails at $z$.
Thus each label is bad on its marked set.

Keep $2^{131}$ masks. For each pair, equality of labels rules out at
most $n$ choices of $z$ by the root bound for $L_T-L_{T'}$.
If desired one can also avoid all extra agreements. For every mask and
every grid point $x$, the polynomial
$D_0(z)+(x-z)L_T(z)$ is nonzero, as seen at $z=x$, and has degree
below $n$. The number of forbidden choices from extra agreements and
the excluded roots of $D_0$ and the grid is at most $2^{131}n^2+2n$.
Over the remaining choices the average number of colliding label pairs
is at most
$$
              \frac{n\binom{2^{131}}2}{q-2^{131}n^2-2n}<2^{38}.
$$
Choose one such $z$ and retain $2^{130}$ distinct labels.
The sum of two agreement indicators is determined by the 144 pairwise
orientation counts, each in $\{0,1,2\}$. There are at most $3^{144}$
sums. In particular the fraction with a unique representation is at most
$3^{144}/\binom{2^{130}}2<2^{-30}$.

## The obstruction to any constant direction

The numerator of $v$ over $D$ is $(X-z)A_0+D_0$, coprime to $D$.
Thus $v$ alone has degree $d$. To justify minimality on a finite
grid, compare any competing description of degree $b<d$ by cross
multiplication. The resulting polynomial has degree below $k+d+b\le n$
and vanishes on the whole grid, so the rational functions coincide.
This argument allows the competing denominator to vanish at grid sites.

For a finite direction $u+t v$ the numerator modulo $D_0$ equals
$(1+t(X-z))A_0$. It cancels at most one degree of $D_0$, including
multiplicities at zero. Its value at $z$ is $tD_0(z)$, so cancellation
there occurs only at $t=0$, which has no cancellation on $D_0$.
Cross multiplication as above proves the lower bound $d-1$. The
direction $u$ attains it, since its numerator vanishes at $z$.
Yet
$$
                (X-z)v-(X-z)^2u=(X-z)w(z)+1.
$$
This relation explains why a moving ratio recovers the scalar list
even when no constant direction is short.

This is a written construction. The
[finite control](../../../scripts/probes/probe_mca_moving_direction.py)
checks the counting inequalities and the folded messages in a smaller
field.
