# Taylor rank with bounds on all intervals of three suffix sums

This is a written proof with executable checks. It concerns the enlarged local image in §1 of [the capped rank calculation](mca-capped-rank.md) and the integer binomial evaluation of [the general Taylor rank theorem](all-order-taylor.md). A [separate application](mca-interval-minor.md) gives a numerical improvement for Grand MCA. The proof of the rank formula here is written mathematics.

## One additional bound

Use the notation of [the capped rank calculation](mca-capped-rank.md). In a fixed total jet degree $t$, let $(u,i,j,l)$ be the four jet exponents, $I=i+2j+3l$, $z=j+2l$, $e=W-I$, $f=L-l$, and $a=J-z$ for the new cap $z\le J$. Write $G_0$ for the old eight-term minimum. The correct replacement is
$$
 G=\min\left(G_0,\ u+B,\ e+B,\ \left\lfloor\frac{2e+i+B}{2}\right\rfloor\right),
 \qquad B=\min(2a,a+f,j+a).                                      \tag{1}
$$
The endpoint of the compressed band is $M_*=z+G$. In particular $g>e+a$ really occurs. The last determinant in the table makes the product construction work in exactly this regime. Every test $r\le G$ remains linear after clearing denominators and distributing minima.

**First failed formula, minimal in $W$.** Set $(t,W,L,J,M)=(2,3,0,0,2)$. The first attempt used $\min(G_0,u+i+j+a,e+j+a,\lfloor(2e+i+j+a)/2\rfloor)$. The band consists solely of $(2,0,0)$ and compresses to $(0,0,0)$. For $(i,j,l)=(1,0,0)$ we have $u=1,e=2,f=a=0$. The proposed gain is 2, while (1) gives 1. At $m=3$ the proposed contribution for the whole degree-two layer is 3 instead of 4 per scalar exponent. For $W\le2$ a discrepancy would need $G_0\ge2$ since $G_0\ge1$ implies $u,e\ge1$ and all new tests then allow 1. But $G_0\ge2$ requires $e+i+j\ge2$, hence $j=l=0$ if $W\le2$ and equality holds. If $i=0$, then $e=2$ and $u\ge1$. For $a=0$ both formulas require $g\le u$, and for $a\ge1$ both allow 2. If $i=1$ then $e=1$, and $a=0$ forces $g\le e$ in both formulas, while $a\ge1$ allows 2. With $i=2$ one has $e=0$, impossible. This proves minimality. A failure with positive $J$ is $(t,W,L,J,M)=(3,4,0,1,3)$ at $(1,1,0)$, also valid with $L=1$.

## Statement including two optional caps

Allow all six nonempty contiguous intervals of the suffix coordinates to have their own upper bounds. For nonnegative integers $t,W,L,J,K,N$, take the integer band
$$
 P_M=\{t\ge x_1\ge x_2\ge x_3\ge0,\quad x_3\le L,\quad
 x_2+x_3\le J,\quad x_2\le K,\quad x_1+x_2\le N,\quad
 M\le x_1+x_2+x_3\le W\}.
$$
The additional jet caps are $j+l\le K$ and $i+2j+2l\le N$. Set $K=N=W$ to omit them. Let $E_M$ be the result of replacing each fiber by an initial interval of the same length in order $x_3,x_2,x_1$. For $r=(i,j,l)\in\mathbb N^3$ define the slacks
$$
 u=t-i-j-l,\quad e=W-I,\quad f=L-l,\quad a=J-j-2l,\quad
 b=K-j-l,\quad c=N-i-2j-2l .
$$
Here $c$ is a slack, unrelated to the scalar exponent. Reject any negative slack. Set
$$
 E=\min(e,c),\qquad A=\min(u,E),\qquad B=\min(2a,a+f,j+a,2b,b+f).
$$
Then $r\in E_M$ exactly when $M\le z+G$, where
$$
 G=\min\left(3A,2A+f,
 \left\lfloor\frac{6E+3i}{4}\right\rfloor,
 \left\lfloor\frac{4E+2i+f}{3}\right\rfloor,
 E+i+f,e+i+j,A+B,\left\lfloor\frac{2E+i+B}{2}\right\rfloor\right).    \tag{2}
$$
For $K=N=W$ we have $c=e+l$, $b\ge e$ so the two $b$ terms are redundant in the feasibility test below. This gives (1).

The matrix on rows $x\in P_M$ and columns $r\in E_M$ of $\prod_{q=1}^3\binom{x_q}{r_q}$ has determinant $\pm1$. Over every field the rank using **all** nonnegative columns of weight $I<y$ is precisely $\#\{r\in E_M:I<y\}$ for every integer $y$. For ordinary polynomial evaluation use characteristic zero or characteristic $>W$ as in the cited band theorem.

## Successive fibers

Put $g=M-z$. With $x_1,x_2$ fixed the $x_3$ interval is
$$
 [\max(0,M-x_1-x_2),\ \min(x_2,L,J-x_2,W-x_1-x_2)] .
$$
For $l+1$ entries require $f\ge0$, $M\le W-l$, $x_1+J\ge M+l$ and
$$
 l\le x_2\le\min(x_1,K,J-l,W-l-x_1,N-x_1),\quad
 x_1+2x_2\ge M+l,\qquad x_1+x_2+f\ge M.
$$
Here we included the upper bounds already imposed on $x_2$. For $j+1$ entries of this interval test its lower requirements at the upper endpoint minus $j$. Write $x_1=j+l+w$. That test point is $x_2=l+R(w)$ with
$$
 R(w)=\min(w,b,a,i+E-w).
$$
Thus the admissible $w$ satisfy
$$
 w\le i+u,\quad R(w)\ge0,\quad w+j+a\ge g,\quad
 w+2R(w)\ge g,\quad w+R(w)+f\ge g.
$$
The last two inequalities must hold for **each** of the four arguments of $R$. In particular they cannot be checked using only the old upper bound. These are linear interval tests, and $M\le W-l$ says $g\le e+i+j$.

Having $i+1$ entries is equivalent to the entire integer interval $[v,v+i]$ passing for some $v$. The nonnegativity tests imply all six slacks are nonnegative and $0\le v\le A$. For $g\le0$ these slacks suffice by taking $v=0$. For $g\ge0$ one can restrict to $v\le g$ by lowering a larger $v$ to $g$, since increasing tests still hold there and decreasing tests improve. Write
$$
 h=g-v,\qquad p=e-v,\qquad q=E-v.
$$
Evaluating increasing tests at $v$ and decreasing tests at $v+i$ gives exactly
$$
 0\le h\le\min(2v,v+f,2a,a+f,j+a,2b,b+f,i+2q,i+q+f,i+p+j).       \tag{3}
$$
In particular $q\le p$. The $i+2q$ test says $v\le2E+i-g$. The last two tests are independent of $v$ after cancellation. All others favor larger $v$. Thus take $v=\min(g,A,2E+i-g)$ and require $v\ge0$. Expanding $g\le3v,2v+f,v+B$ gives (2) together with those last two tests. Conversely (2) guarantees $2E+i-g\ge0$ by $4g\le6E+3i$. This proves the endpoint in both directions.

## Integer pivots

Represent a row by $X^{x_1}Y^{x_2}Z^{x_3}$. Order expansion exponents at $(1,1,1)$ increasingly by $(I,l,j,i)$. This additive order makes first monomials multiplicative. The free factors $X-1,X(Y-1),XY(Z-1)$ supply individual copies of $i,j,l$ with no slack cost and gain zero.

In the table every factor costs one $u$, one $e$ and one $c$ before the extra costs shown. Each has first coefficient $+1$, first exponent $(i,j,0)$ as given, and minimum support sum $j+1+H$ where $H$ is the number of extra units. For example, slack cost $a$ is the largest $x_2+x_3$ on its support minus $j$. All other costs are obtained from the six slack definitions in the same way.

| $H$ | $(i,j)$ | factor | extra $e,c$ | $f,a,b$ |
|---:|:---:|:---|:---:|:---:|
|0|0,0|$X$|0,0|0,0,0|
|1|1,0|$X^2-XY$|0,0|0,1,1|
|1|0,0|$XY$|1,1|0,1,1|
|2|2,0|$X^3-2X^2Y+XYZ$|0,0|1,2,1|
|2|1,0|$X^2Y-XYZ$|1,1|1,2,1|
|2|0,0|$XYZ$|2,1|1,2,1|
|2|0,1|$X^2Y(Y-Z)$|1,1|1,1,1|
|2|2,1|$F$|0,0|1,1,1|

The last two rows are called special doubles. The new factor is
$$
 F=\det\begin{pmatrix}
 X(X^2-XY)&X-1\\
 (XY)^2-X(XYZ)&XY-X
 \end{pmatrix}.
$$
Its seven support points are $(2,2,0),(2,1,1),(3,2,0),(3,1,0),(4,1,0),(4,0,0),(3,1,1)$ with coefficients $1,-1,-2,1,1,-1,1$ respectively. Its expansion can be read from
$$
 F=X^2\left[(Y-1)\big((X-1)^2+(1-2X)(Y-1)\big)+(X-1)Y(Z-1)\right].
$$
The weight-four terms have exponents $(2,1,0),(0,2,0),(1,0,1)$ in that order, with coefficients $1,-1,1$. This gives the desired initial term even in characteristic two. The other entries follow by inspection, with $(X-1)^2$ preceding $Y-1$ at weight two. For the example $t=4,W=5,L=1,J=2$, $r=(2,1,0)$, one has $g=3>e+a=2$ and this determinant alone works. Every other table row and free factor has gain at most its $e+a$ cost, so products of those alone cannot cover that case. Indeed minimum and maximum support weights are additive on products over a domain by multiplication of extremal forms, and the first exponents also add.

## Proof that the table suffices

It suffices to construct a product at $g=G$, since its support then works for all lower endpoints. Take $v,h,p,q$ from (3). Choose $v$ table factors. Their basic costs fit, and we must distribute $h$ extra units, placing zero, one, or two per factor. Write
$$
 R=(h-i)_+,\qquad s=\max(0,h-a,R-p),\qquad
 d=\max(s,h-v,h-b,R-q).
$$
Use $d$ doubles, $s$ of them special, $h-2d$ singles and $v-h+d$ zero-unit factors.

Indeed $s\le j$ by $h\le j+a,i+p+j$. Also $d\le\min(f,\lfloor h/2\rfloor)$. For the bound by $f$ use $h\le a+f,v+f,b+f,i+q+f$ and $q\le p$. For the half bound use $h\le 2a,2v,2b$ and $R\le\min(h,2q)$, whence $R-q\le R/2$. The counts are nonnegative. The total $f,a,b$ costs are $d,h-s,h-d$, all affordable.

It remains to fit the $i$ copies and extra $e,c$ costs. Begin with each unit using one $i$, so each special initially uses $(2,1)$. We must save at least $R$ copies of $i$. On $k=\min(s,\lceil R/2\rceil)$ special doubles use $(0,1)$, saving $2k$ copies and costing $k$ extra of both $e,c$. If $2k\ge R$, this suffices and $k\le q\le p$. Otherwise $k=s$ and $y=R-2s$ further copies must be saved among $h-2s$ ordinary units. Save them in pairs inside ordinary doubles first, then singly wherever possible. The total extra $e$ is $s+y=R-s\le p$. The total extra $c$ is
$$
 s+\max(\lceil y/2\rceil,y-(d-s))=\max(\lceil R/2\rceil,R-d)\le q.
$$
In fact each ordinary factor with any saving costs one extra $c$, and each ordinary double can save two. The available extra $c$ is $c-v\ge q$. This proves feasibility in all cases.

Use the free factors for all unused $i,j$ and all $l$. Support inequalities add under products, and every factor is supported on decreasing triples. Minimum sums add to at least $z+v+h=z+G$. The first monomial is the required one with coefficient 1. Since compression preserves cardinality, these integral row combinations restricted to columns $E_M$ form a square unit triangular matrix. Its determinant is the product of two integer determinants, so each is a unit. Consequently the combinations form a basis over every field, and restricting to weight below $y$ kills exactly the rows with first weight at least $y$, retaining independence of the rest. This proves the evaluation theorem.

## Local Taylor image

For the enlarged source under the old total and jet caps $H,V$ and all six interval bounds above, the exact local rank is
$$
 \sum_{u,i,j,l}(H+1-t)\,(m-u-G)_+,
 \qquad t=u+i+j+l\le\min(H,V),
$$
summed over allowed quadruples. Here $x=(i+j+l,j+l,l)$ translates the other upper caps to jet exponents. All interval upper bounds are preserved by lowering jet indices, so the basis changes in §5 of [the general Taylor rank theorem](all-order-taylor.md) preserve the space both ways. Recentring the zeroth jet by the scalar line also preserves it. Use that argument's normalized substitution in arbitrary characteristic, or the factorial-scaled MCA coordinates of [the capped rank calculation](mca-capped-rank.md) in characteristic greater than three.

For clarity, in degree $t$ at a fixed scalar exponent the two low-weight projections in the rescaled input and alternating bases have cutoffs $y$ and $M=m+y-t$. The input kernel of the first projection enforces nonnegative coefficient powers and the second projection keeps the surviving output. Writing these projections as $A_y,B_M$, the desired block rank is $\operatorname{rank} B_M-\operatorname{rank} A_y+\operatorname{rank}(A_y|_{\ker B_M})$ by rank-nullity. The latter rank is binomial evaluation on $P_M$ below $y$ by the filtered change to consecutive ratios of alternating coordinates. The unrestricted low-weight coefficient projection has the same rank since the original capped expansion has zero outside the allowed columns. Blocks are disjoint by the coefficient-power shift. Summing in $y$ gives per triple $m-t+(M_*-I-m+t)_+$, since the correction counts $I<y\le M_*-m+t$. Compression preserves cardinality for every $M=1,\ldots,W$, so $\sum M_*=\sum I$ layerwise. Thus after summation we may use $(m-t+I-M_*)_+=(m-u-G)_+$. The scalar multiplicity is $H+1-t$. This calculation is an upper bound with a finite source cutoff. It gives no automatic numerical benefit for a particular MCA auxiliary. In a quotient comparison subtract the actual maxima for each added weight, which are additive on nonzero products by taking highest parts.

## Reproduction

Run the [band and pivot checks](../../../scripts/probes/probe_mca_interval_rank.py) from the repository root.

```sh
python3 -B scripts/probes/probe_mca_interval_rank.py
```

The first sweep compares the failed and corrected formulas to direct compression for all 22,111 bands through $W=12$, with 4,746 failures of the suggestion and none of (1). Bounds above the enumerated ranges add no rows. The rest of the program multiplies out the new determinant and checks (2) on all 59,619 bands through $W=7$, expands every table entry and 1,530 products, and compares 1,728 direct normalized Taylor substitution matrices over fields of orders 2, 3 and 65537 to the formula. These are local calculations only. The proof above is independent of those finite checks.
