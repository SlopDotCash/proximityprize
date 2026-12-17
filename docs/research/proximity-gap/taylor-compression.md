# Exact order-four Taylor band rank by successive integer compression

The [plane bounds](monge-planes.md) count a spanning family and limit
the number of points that can detect each part of it. A different
approach gives the exact evaluation rank. First count the lengths of
nested intervals in the set of points. Then construct an integer
combination of points for every predicted pivot. The second step is what
makes the count valid for **every weight cutoff at once**.

This is a written proof with executable checks. It concerns one enlarged
local interpolation space. Dependencies between sites, restrictions on
the original source space and the final list threshold are separate
questions.

## The evaluation theorem

For nonnegative integer caps with $0\le M\le W$, let
$$
 P=\{(x,b,h,k)\in\mathbb N^4:t\ge x\ge b\ge h\ge k,\ k\le c,
               \ M\le x+b+h+k\le W\}.
$$
Write $w=W-M$. Compress each fiber along $k$ to the initial interval of
the same cardinality, then do the same for $h,b,x$ in that order. Call
the result $E$, with coordinates $(i,j,a,r)$ and weight $i+2j+3a+4r$.
It has size $|P|$. Here is the exact rank of the evaluation of all
polynomials in $x,b,h,k$ of respective variable weights $1,2,3,4$
and weight strictly below the integer $y$, over characteristic zero or
characteristic greater than $W$.

$$
 \boxed{H(t,W,M,c,y)=\sum_{r,a,j}
     [\min(y-2j-3a-4r,\ R-L+1)]_+.}
$$

Here $n_+=\max(n,0)$. The sum uses nonnegative triples with $r\le\min(c,w)$,
$a+2r\le w+c$, $2j+3a+4r<y$. Define
$$
 d=j+a+r,\quad g=(a+r-w)_+,\quad U=W-2r-a-g,\\
 L=\max\left(d,\left\lceil\frac{M+3j+2a+r}{4}\right\rceil,
             \left\lceil\frac{M-c+2j+a+r}{3}\right\rceil\right),\\
 R=\min\left(t,U-d,2U-M-r+c-a-2j,
             \left\lfloor\frac{3U-M-r-2a-3j}{2}\right\rfloor\right).
$$
The full binomial evaluation matrix on $P$ with columns $E$ has determinant
$\pm1$ over the integers. The weighted prefix has rank exactly the count
above, even in arbitrary characteristic when using integral binomial
entries. Ordinary monomials agree in the stated characteristic range
by falling factorial conversion and reduction on each coordinate's
interval $[0,W]$. Indeed, indices above $W$ give zero binomial
columns, and dividing powers by $\prod_{q=0}^W(X-q)$ in each variable
only lowers weight. The remaining factorials are invertible.

For the [enlarged Taylor block](telescoping-quotient.md#initial-rank-in-the-auxiliary-space)
take $M=m+y-t$ where $m$ is the multiplicity and $t$ is the total jet
degree. For $1\le M,y\le W$ the local rank is
$C_c(t,M)-C_c(t,y)+H(t,W,M,c,y)$, where $C_c(t,q)$ counts nonnegative
quadruples of sum at most $t$, weight below $q$ and last entry at most
$c$. To recall the linear algebra, project in the two Taylor bases to
coefficients below $y$ and $M$ respectively. For projections $A,B$ on
the same source, subtracting the dimension of their common kernel gives
$\operatorname{rank}(B|_{\ker A})=\operatorname{rank} B-
\operatorname{rank} A+\operatorname{rank}(A|_{\ker B})$. The last
projection evaluates binomial columns on $P$ by the linked basis
change. The compressed indices below $y$ themselves obey $r\le c$
and $i+j+a+r\le t$ since $L\ge d$ and $R\le t$. Thus even restricting
the columns to those counted by $C_c(t,y)$ retains the full rank.

## Counting the successive fibers

At fixed $x,b,h$, the interval of $k$ is
$[\max(0,M-x-b-h),\min(c,h,W-x-b-h)]$. At least $r+1$ entries
requires $r\le\min(w,c)$ and leaves precisely the $h$ interval
$$
 [\max(r,M+r-c-x-b,\lceil(M+r-x-b)/2\rceil),\min(b,W-r-x-b)].
$$
At least $a+1$ entries requires $a+2r\le w+c$ and leaves the $b$ interval
$$
 [\max(a+r,\lceil(M+r-c+a-x)/2\rceil,
             \lceil(M+r+2a-x)/3\rceil),\min(x,U-x)] .
$$
Requiring at least $j+1$ entries gives exactly $L\le x\le R$.
Thus $(i,j,a,r)\in E$ iff the cap conditions hold and $0\le i\le R-L$.
This proves the count for the weighted part of $E$. By itself compression
does not show that taking a weighted prefix gives the correct rank.

## Integer pivots

Use indeterminates $X,B,H,K$ and identify a point with its monomial.
In the expansion of $X^x B^b H^h K^k$ in powers of
$X-1,B-1,H-1,K-1$, the coefficient at $(i,j,a,r)$ is exactly
$\binom xi\binom bj\binom ha\binom kr$, the corresponding binomial
evaluation entry. An integer linear combination of points is a polynomial
$F$ supported on
$P$. Expand at $(1,1,1,1)$, ordering exponents increasingly by
$(i+2j+3a+4r,r,a,j,i)$. This order is invariant under addition.
Thus the first exponents add and their coefficients multiply under
products. The product support is contained in the Minkowski sum of
the supports, so the parameters $(t,W,M,c)$ can be added too.

We construct for each $e\in E$ a polynomial $F_e$ with first exponent $e$
and coefficient $1$. The expansion matrix on all $E$ is then unit upper
triangular. It is the product of the square integer matrix forming
$F_e$ out of the points with the square binomial evaluation matrix. Both
have determinant $\pm1$. On all columns of weight $<y$, transformed
rows with $\mathrm{wt}(e)\ge y$ vanish and the other rows exhibit the
unit triangular minor. This proves both directions of the rank formula.

Here are the building blocks. A first exponent denoted by a letter means
the corresponding unit vector.

|First|Polynomial|$(t,W,M,c)$|
|---|---|---|
|$X$|$X-1$|$(1,1,0,0)$|
|$B$|$X(B-1)$|$(1,2,1,0)$|
|$H$|$XB(H-1)$|$(1,3,2,0)$|
|$H$|$X^2 B^2 H(H-K)$|$(2,6,6,1)$|
|$K$|$XBH(K-1)$|$(1,4,3,1)$|

Two more tables use parameters $s,n,I,J$. Their first exponent is
$(I,J,0,0)$ and their caps are
$$
 (1+I+J,1+s+n+J,1+s+n+J,\mathbf 1_{n>2-s}).
$$
For $s=0$ use $I=n,J=0$.

|$n$|Polynomial|
|---|---|
|0|$X$|
|1|$X^2-XB$|
|2|$X^3-2X^2B+XBH$|
|3|$X^4-3X^3B+2X^2BH+X^2B^2-XBHK$|

For $s=1$ use any $I+J\le n$.

|$n,I,J$|Polynomial|
|---|---|
|0,0,0|$XB$|
|1,0,0|$XBH$|
|1,1,0|$X^2B-XBH$|
|1,0,1|$X^2(B^2-BH)$|
|2,0,0|$XBHK$|
|2,1,0|$X^2BH-XBHK$|
|2,0,1|$X^2(B^2H-BHK)$|
|2,2,0|$X^3B-2X^2BH+XBHK$|
|2,1,1|$X^3(B^2-BH)-X^2(B^2H-BHK)$|
|2,0,2|$X^3(B^3-2B^2H+BHK)+X^2 B^2(H^2-HK)$|

These finite identities follow by direct expansion, also checked in
the [integer tests](../../../scripts/probes/fourth_order_lists/test_taylor_compression.py).
The last row illustrates the key cancellation. Without
the second summand the linear $H-1$ term has coefficient $-1$ and weight
three. The summand on the adjacent plane cancels it while retaining the
coefficient $1$ at $(B-1)^2$.

## Why these factors suffice

Fix any $(i,j,a,r)\in E$. Put $C=c-r$,
$u=L-d$ and $v=\min(u,U-L-i-d)$. Then $0\le v\le u$. The interval
conditions give
$$
 t\ge i+d+u,\qquad W\ge i+2j+3a+4r+u+v+g,\\
 M\le j+2a+3r+\min(3u+\min(u,C),i+u+2v+\min(v,C)).
$$
To see the two bounds on $M$, the lower endpoint of the $b$ interval
is at most $a+r+q$ exactly when $q\ge0$ and
$M\le x+a+2r+2q+\min(q,C)$. At $x=L$ use $b=a+r+u$, and at $x=L+i$ use $b=a+r+v$ as
the smallest member of a run of $j+1$ consecutive $b$ values. If $v=u$
the lower inequalities at the right endpoint are automatic from the
left endpoint. If $v<u$ the right endpoint uses the highest such run.
In addition $C\ge g$ by $a+2r\le w+c$. If $g>0$, combining the lower
bound for $W$ with $M\le j+2a+3r+i+u+3v$ and $w=a+r-g$
gives $2v\ge j+2g$. Thus $u,v\ge g$ in every case.

Take $r$ factors of type $K$, $a-g$ of the first type $H$ and $g$ of
the second type $H$. Subtract their caps, obtaining
$$
 t'=t-r-a-g,\quad W'=W-4r-3a-3g,\quad
 M'=M-3r-2a-4g,\quad C'=C-g .
$$
Replace $u,v$ by $u'=u-g,v'=v-g$. We have $W'-M'=w-r-a+g\ge0$ and
$$
 t'\ge i+j+u',\qquad W'\ge i+2j+u'+v',\\
 M'\le j+\min(3u'+\min(u',C'), i+u'+2v'+\min(v',C')).
$$
Negative $M'$ causes no problem as we only require a lower bound.

Use $u'$ factors from the two tables, the first $v'$ with $s=1$ and
the rest with $s=0$. Allow the first $C'$ positions a fourth-coordinate
cap of one, and the rest zero. Thus each position admits any $n$ from
zero through $2-s$ plus its allowed cap. Allocate a total
$$
 N=(M'-j-u'-v')_+
$$
to the positions, filling the $s=1$ positions first. Their capacity is
$A=v'+\min(v',C')$. The preceding inequalities say exactly that
$N\le 2u'-v'+\min(u',C')$ and $N\le i+A$. Hence both the total capacity
and the $i$ required by the $s=0$ positions suffice.

On the $s=0$ positions spend $I=n$. On the $s=1$ positions spend as
much of the remaining $i$ and $j$ as possible subject to $I+J\le n$.
This spends $\min(i+j,N)$ in total. Use the first two elementary factors
for all leftover $i,j$. The resulting residual product has first exponent
$(i,j,0,0)$, first-coordinate cap $u'+i+j$, and last cap at most $C'$.
Its minimum sum is $u'+v'+j+N\ge M'$, its maximum sum
$$
 u'+v'+j+N+(i+j-N)_+
   =\max(u'+v'+i+2j,M')\le W'.
$$
Combining with the previously extracted factors proves the construction.

## Summing the positive blocks

For fixed $m,W,v_{\rm cap},c$ and $1\le M\le W$ sum $H$ over
$1\le y\le W$ subject to $0\le t=m+y-M\le v_{\rm cap}$.
Put $Y=\min(W,v_{\rm cap}+M-m)$.
Let $R_*$ be $R$ with the $t$ term removed. Define
$$
 A=\max(2j+3a+4r,M-m+L-1),\quad D=(R_*-L+1)_+,\qquad
 T(n)=n_+(n_+ + 1)/2.
$$
Substituting $t=m+y-M$, the contribution for a fixed triple is
$\min((y-A)_+,D)$. Indeed the moving $t$ contributes the length bound
$y-(M-m+L-1)$ and the weight contributes $y-(2j+3a+4r)$.
If $t<0$, then $t-L+1\le0$ already. The sum over all positive $y$ through $Y$ is exactly
$T(Y-A)-T(Y-A-D)$. This eliminates one parameter in an all-block counter.
The remaining indices are $M,j,a,r$.

## Summing a second variable

At fixed $M$ and $0\le r\le\min(c,w)$ with $4r<Y$, use $z=j+2a+3r$ and $u=a+r$.
Then $3r\le z<Y$ suffices since $2j+3a+4r\ge z$. The inner range is
$r\le u\le\min(\lfloor(z-r)/2\rfloor,w+c-r)$.
Put
$$
 \ell=\max(0,\lceil(M-z)/4\rceil,\lceil(M-c-z+r)/3\rceil),\quad
 G=\max(z,M-m+\ell-1),\quad s=\min(w,u),\\
 \beta=\max(0,z-w-c-s,\lceil(z-w-r-s)/2\rceil),\\
 D_0=W-2z+s+r+1-\ell-\beta,\qquad B=Y-z+r-G.
$$
Indeed $d=z-u-r$, $L=d+\ell$, $R_*=W-z-(u-s)-\beta$.
The summand is exactly zero for $D_0\le0$ and otherwise
$T(B+u)-T(B+u-D_0)$. Subdivide the $u$ interval at
$w,z-w-r,z-w-2c+r$ and by parity. On each part $D_0$ is affine
and nondecreasing. In detail, put $q=z-w-r-s$ and $b=c-r\ge0$.
Then $\beta=\max(0,q-b,\lceil q/2\rceil)$ equals zero for $q\le0$,
$\lceil q/2\rceil$ for $0\le q\le 2b$, and $q-b$ thereafter.
The expressions agree at the boundaries. Before $u=w$ these
transitions occur at the indicated cuts and after it $s$ is constant.
On each parity class the ceiling is affine. Remove the initial
nonpositive stretch of $D_0$. Both terms
are now triangular numbers of affine arguments on a progression.
For either progression, reverse it if the step is negative and discard
nonpositive arguments. If $n$ arguments remain, starting at $b>0$
with step $d\ge0$, their sum of triangular numbers is
$$
 nT(b)+\binom n2\big(T(b+d)-T(b)\big)+\binom n3 d^2,
$$
since the second difference is $d^2$. This takes constant cost per
part. The full positive-band evaluation sum takes
$O(W^2(1+\min(c,W)))$ integer operations and constant auxiliary space.

## A strict example

For $(t,W,M,c,y)=(4,8,6,2,8)$ the three nonempty plane sizes are
$4,9,9$. There are 22 points and 22 columns after the restrictions in
[the plane count](monge-planes.md#1-a-single-formula-for-the-entire-board).
The exact rank is 21. In particular $(j,a,r)=(2,1,0)$ admits $i=0$
under those restrictions but $L=4$ and $R=3$ here. One can see the
dependence directly from
$$
 (b-2)(b-3)(b+3h-4)=0.
$$
Indeed $1\le b\le4$, and $b=1$ forces $h=1$ while $b=4$ forces $h=0$.

## Reproduction

Run from the repository root with Python 3.10 or newer.

```sh
python3 -B scripts/probes/fourth_order_lists/test_taylor_compression.py
```

The [reference counter](../../../scripts/probes/fourth_order_lists/taylor_compression.py)
implements the single-block formula in `exact` and the sum at fixed
$M$ in `layer`. The tests expand all 19 factors over the integers,
compare the predicted pivots with literal compression through $W=12$,
and check the product construction for each such pivot. They also
compare ordinary columns modulo 65537 and integral binomial columns
modulo 2 and 3 with the predicted ranks 21, 25 and 105 on three bands.
Separate checks compare the entire local rank with direct Taylor
substitution and the progression sums with individual block counts.
