# Combined rank from overlapping sublists

At half rate and length $2^{30}$, any list exceeding the BLS scalar
budget at **549,453,955 agreements** has combined affine dimension
at least **132** for the messages and monic complementary locators.
At sum 132 the message dimension must lie between 60 and 72 inclusive.
The lower bound of 132 holds down to 547,314,799 agreements.

This strengthens the [binomial rank bound](shared-locator-rank.md#two-ways-to-recover-a-label)
in this agreement range without a differential equation hypothesis.
It holds for every injective grid, received word, positive finite
interleaving width and choice of the marked hits of the stated size.
General lists still have no corresponding upper bound on the sum
of dimensions. The unrestricted overflow threshold remains open.

## Weighted overlap inequality

Let $M\ge2$ labels carry pairs of rows $u_i,v_i$ on a common
finite set of sites with nonnegative weights. The two row families
may use different fields. Suppose their ranks are at most $r+1,s+1$
respectively for positive integers $r,s$. Require
$$
 \operatorname{supp}u_i\cap\operatorname{supp}v_i=\varnothing,\qquad
 w(\operatorname{supp}u_i\cap\operatorname{supp}v_j)\ge g>0
 \quad(i\ne j),
$$
where $w$ sums site weights. For each label partition the sites
into hits containing $\operatorname{supp}v_i$ and misses containing
$\operatorname{supp}u_i$. Sites where both entries vanish may be
assigned either way, independently for each label.

Call a site active if some $u$ entry and some $v$ entry there are
nonzero. Let $a_i,b_i$ be label $i$'s hit and miss weights on
active sites, with means $a,b$. Then $a_i,b_i\ge g$ by the ordered
crossings and $a_i+b_i=W=a+b$ for every label. Put
$$
 C=\binom{r+s}{r},\qquad
 F(t)=\max_{j\ge1,\ j\in\mathbb Z}\left(j-\binom j2 t\right)
 \quad(t>0).
$$
The difference from line $j$ to line $j+1$ is $1-jt$, so
$j=\lceil1/t\rceil$ attains the maximum. The function is convex
and nonincreasing. We claim
$$
 M F\left(\min\left\{\frac a{rg},\frac b{sg}\right\}\right)\le C .
 \tag{1}
$$
Thus either mean may be replaced by an upper bound, including the
corresponding mean before restricting to active sites.

## Proof by sublists

At an active site $x$ let $H(x)$ be the labels hitting it and
$K(x)$ the others. Coordinate evaluation at $x$ is nonzero on
the $u$ row space and kills the rows in $H(x)$. Hence the $u$
rank on this sublist is at most $r$. Likewise the $v$ rank on
$K(x)$ is at most $s$. All ordered crossings within a sublist
are preserved, even after restricting to its own active sites.

No two $u$ rows are proportional, by crossing with one of their
$v$ rows. If $r=1$, each active site therefore has at most one
hitting label. Each $v$ row has some nonzero entry on the active
sites, so their restrictions are independent and $M\le s+1$.
Crossing $u_i$ with the other $v$ rows uses disjoint sets, hence
$b_i\ge(M-1)g$. Together with $a_i\ge g$ this reduces (1) to
$M F((M-1)/s)\le s+1$. The first line follows from $M\le s+1$.
For $j\ge2$ use
$$
 4\left[s(s+1)-M\left(js-\binom j2(M-1)\right)\right]
 =(2s+1-jM)^2+jM(j-2)(M-2)-1\ge0 .
$$
If $j=2$ or $M=2$ the square is odd. Otherwise the product is
at least nine. The case $s=1$ follows by exchanging the families
and interchanging hits and misses.

For $r,s\ge2$ induct on $r+s$. Fix $j\ge1$ and put $c=\binom j2$,
$p=r/(r+s)$. On $H(x)$ the active set only shrinks, so each
child miss weight is at most its inherited $b_i$. Apply (1) with
caps $r-1,s$ to that child, using just the miss argument and line
$j$. This gives
$$
 \sum_{i\in H(x)}\left(j-\frac{c b_i}{sg}\right)
 \le\binom{r+s-1}{r-1}=pC .
$$
For a singleton the same inequality follows from $b_i\ge g$ in
the parent and $F(1/s)=(s+1)/2\le\binom{r+s-1}{r-1}$. An empty
child costs zero.

Multiply by the weight of $x$ and sum over parent active sites.
Label $i$ occurs with total weight $a_i$ across the hit sublists.
Thus
$$
 jMa-\frac c{sg}\sum_i a_i b_i\le WpC,\qquad
 \sum_i a_i b_i=Mab-\sum_i(a_i-a)^2 .
$$
Dropping the nonnegative variance contribution on the left and
repeating with the miss sublists gives
$$
 Ma\left(j-\frac{cb}{sg}\right)\le WpC,\qquad
 Mb\left(j-\frac{ca}{rg}\right)\le W(1-p)C .
$$
If $a/r\ge b/s$ then $a\ge pW$ and the first inequality proves
(1) after maximizing over $j$. Otherwise $b\ge(1-p)W$ and the
second proves it.

## Reed–Solomon lists

On $n$ injective sites let $M\ge2$ distinct polynomials of degree
at most $D$ each agree with one word $y$ on a chosen set $S_i$ of
$A>D$ sites. Take unit weights and use
$$
 u_i=y-f_i|_\Omega,\qquad v_i=L_i|_\Omega,\qquad
 L_i(X)=\prod_{x\in\Omega\setminus S_i}(X-x).
$$
The hits are the marks $S_i$. Each $v_i$ is supported exactly there.
On $S_j$ at most $D$ sites have $f_i=f_j$ for $i\ne j$, giving
$g=A-D$. In particular $A<n$. For affine dimensions $r,s$ of the
messages and locators the row ranks are at most $r+1,s+1$ by
translation and evaluation. For interleavings, packing the rows by
successive powers of an indeterminate preserves distinctness and
hits. The affine dimension over the rational function field is at
most the original message dimension, and locator dimension is
unchanged.

Using $a\le A$, $b\le n-A$ gives
$$
 M\le\left\lfloor
 \frac{\binom{r+s}{r}}
 {F\left(\min\left\{\frac A{r(A-D)},\frac{n-A}{s(A-D)}\right\}\right)}
 \right\rfloor .                                             \tag{2}
$$
The miss argument alone also allows the mean actual number of
errors in place of $n-A$, assigning every extra agreement to hits.

Take $n=2^{30}$, $D=2^{29}-1$ and
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
At $A=549453955$ we have $g=12583044$ and $n-A=524287869$.
For $r+s\le130$ the binomial bound alone suffices. At sum 131
the maximum in (2) occurs at $(r,s)=(66,65)$ with $j=2$, giving
$$
 \left\lfloor\binom{131}{66}\frac{817897860}{1111507851}\right\rfloor
 =138850211478582867608153377547265364492<B .
$$
At sum 132 the splits where (2) still exceeds $B$ are precisely
$60\le r\le72$.

Both normalized arguments in (2) decrease with $A$, so each split
bound is nonincreasing. For a dimension cap we can enlarge either
rank allowance to reach that sum. The table gives the first $A$
at which (2) at every split of the stated sum is at most $B$.
Failure of the test one site earlier does not exhibit an overflow.

| Combined dimension cap | First certified agreements |
|---:|---:|
| 131 | 547314799 |
| 132 | 566597577 |
| 133 | 599391568 |
| 134 | 652706105 |
| 135 | 729858042 |
| 136 | 820595691 |

## Limit of the convex correction

Among convex functions of the single argument in (1), $F$ is
pointwise largest if (1) must hold for all rank caps, including
nonminimal ones. Use two sites of weight $g$, rows $u_1=(1,0)$,
$u_2=(0,1)$ and $v_1=u_2,v_2=u_1$. Taking $r=1$ and arbitrary
$s\ge1$ gives $a=b=g$, so any such function at $1/s$ is at most
$(s+1)/2$. Between consecutive reciprocals, convexity bounds it
by the line joining these upper bounds, exactly $F$ there. For
$t\ge1$ take $r=s=1$ and two sites of weight $tg$, retaining the
crossing lower bound $g$. This forces the correction at $t$ to
be at most one. Sharpness for balanced ranks or Reed–Solomon
lists remains a separate question.

Run the [exact verifier](../../../scripts/probes/probe_overlapping_sublists.py)
with assertions enabled. It tests the base identity at small caps,
checks the target also with just $j=1,2$, and maximizes over all
splits on both sides of each cutoff. The general proof is written.

    python3 -B scripts/probes/probe_overlapping_sublists.py
