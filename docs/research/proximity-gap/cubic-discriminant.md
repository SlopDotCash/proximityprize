# A discriminant bound at the quadratic half-rate bottleneck

Put $n=2^{30}$, $D=2^{29}-1$, $723300000\le A\le723342000$,
$\gamma=A-D+4$ and $E=D=536870911$, $U=1000000$. Work over the packed coefficient
field in [half cuts](half-cuts.md), in characteristic exceeding
the support degrees and $10^{10}$. Let $G$ be the remaining product with last degree
two, derivative weight eight and total degree twelve. Write
$\Delta=\Delta_*(G)$, and $g_s$ for the local forward contact of $G$
at the prescribed value at site $s$.

**Claim.** At least one of the following holds.

* $\Delta+8\ge12D+E$.
* Except for fewer than $n^2$ distinct regular solutions, every set $J$
  of $A$ hits of a degree-at-most-$D$ solution satisfies
  $\sum_{s\in J}g_s\le\Delta+\gamma-U$.

Here regular means $G_{Y_4}(X,j_4f)\ne0$ as a polynomial.
This is a written proof with an integer certificate. It only changes
one deletion test. It neither counts all other populations nor supplies
an exact first failure.

## Setting up the contradiction

Let $B(X,Y)=\sum b_i(X)Y^i=[Y_4^2]G$ with $Y=Y_0$. Its ordinate degree
is at most ten. If the degree is below ten, the ordinary
[high-contact frequency argument](filtered-incidence.md#high-contact-on-the-quadratic-product)
already applies because its degree assumption is only on $B$.
The allowance there is $\Gamma+8\le\gamma-U$ throughout the interval
(as follows already from $A-D>186000000$ in the formula for $\Gamma$).

Assume $\deg_Y B=10$ and $e=\Delta+8-12D<E$. Thus
$0\le\deg_X b_{10}\le e$. Let $K=K_3$ be the
[cubic variation](cubic-variation.md#the-quadratic-test)
$$
 K=B_Y+C_{134}+C_{224}+C_{233}.
$$
Its ordinate degree is at most nine and its weighted degree with
weights $(1,D)$ is at most $9D+e$. At a site with $g_s\ge10$,
the three length-three coefficients specialize to zero polynomials
in $Y$ by the [maximal-weight block](filtered-incidence.md#high-contact-on-the-quadratic-product).
If $K$ has degree below nine or vanishes identically, this forces
$b_{10}(s)=0$ at every such site. At every such site $B(s,Y)$ has degree at most nine and is
divisible by $(Y-y_s)^{g_s}$, so it vanishes identically.
Use the same frequency proof as above. To spell out the change,
let $H=\{s:g_s\ge10\}$. Exclude at most ten words with
$B(X,f)=0$. For each remaining word with chosen hits $J$, the
quadratic variation and the roots on $H\setminus J$ give
$$
 \sum_{s\in J} g_s\le \Delta-2D+8+A+|H\cap J|-|H\setminus J|.
$$
If $n^2$ words violated the allowance $\Gamma+8$, at least
$n^2-10\ge n(A-D)$ would remain after exclusion. As in
[filtered incidence](filtered-incidence.md#high-contact-on-the-quadratic-product)
the marked frequencies have squared sum at most $D+1/n$.
Centering them at $1/2$ bounds the average of the last difference
by $A-n/2+\sqrt{n^2/4-n(A-D)+1}$. Integrality contradicts the
strict violations. This is also the argument for $\deg_Y B<10$.
For the full agreement interval one can bound the linear part of
$\Gamma$ using the upper endpoint and the square root using the
lower endpoint, still leaving more than $52,000,000$ of slack in
$\gamma-U-(\Gamma+8)$. We may therefore assume $K$ has degree nine.

Suppose $n^2$ distinct regular words violate the claim.
Discard the at most nineteen satisfying $B(X,f)K(X,f)=0$.
Fix one offending set of $A$ hits for each remaining word. For
their number $L\ge n^2-19$, let $p_s$ be the proportion whose set
contains $s$. Distinct words agree at most $D$ times, so
$$
 \sum p_s=A,\qquad \sum p_s^2\le D+(A-D)/L\le D+1 .
$$

At each hit of a regular solution the order of $G_{Y_4}(X,j_4f)$
is at least $g_s-{\bf1}_{g_s\ge5}$, by the
[second derivative argument](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree).
This separant has degree at most $\Delta-D+4$. Hence each selected set
contains fewer than $U$ sites with $g_s<5$. Discard only the sites of contact below five. Call the rest good.
Thus, retaining the actual excess $e$, we have
$$
 A-U\le\sum_{\rm good}p_s\le A,\qquad
 \sum_{\rm good}p_sg_s>11D+A-4-5U+e.                     \tag{1}
$$

We need two more bounds. At every site of contact at least eleven
both $B$ and $K$ specialize to zero polynomials in the ordinate,
by the same maximal-weight argument. Hence each nonselected site
of that kind supplies at least one root of each evaluation on a
word, even when that word misses. At selected hits the variation
bounds give orders at least $g_s-1-{\bf1}_{g_s\ge10}$ for $B$
and $g_s-2-{\bf1}_{g_s\ge11}$ for $K$.
Writing $H_j=\{s:g_s\ge j\}$, the degree bounds therefore give
$$
\begin{aligned}
 \sum_{s\in J}g_s&\le\Delta-2D+8+A+|J\cap H_{10}|-|H_{11}\setminus J|,\\
 \sum_{s\in J}g_s&\le\Delta-3D+8+2A+|J\cap H_{11}|-|H_{11}\setminus J|.
\end{aligned}
$$
Compare with $\Delta+\gamma-U$ and average. Omitting sites of
contact below five from the left only helps. Thus
$$
 \sum_{\rm good}
 \left(p_s{\bf1}_{g_s<j}+(1-p_s){\bf1}_{g_s\ge11}\right)
 \le (j-9)(A-D)+4+U,\qquad j=10,11.                  \tag{2}
$$

## Two valuations of the cubic variation

At a good site translate $s,y_s$ to zero and abbreviate $g=g_s$.
For each monomial $T^bY^t$ of the translated $K$,
$$
 b+t\ge\max(4,g-2-{\bf1}_{g\ge11}),\qquad 2b+t\ge g-1.     \tag{3}
$$
The ordinary cubic variation gives $b+t\ge g-2-{\bf1}_{g\ge11}$.
For $b=0$ maximal-weight divisibility at the site gives $t\ge g-1$,
since only one ordinate derivative occurs. Thus the extra cases to
exclude are $g=5$, $b+t=3$, and $g\ge11$, $b=1$, $t=g-4$
(where necessarily $t\le9$).

The verifier checks all seven exclusions by explicit linear combinations.
For fixed $g,t,b$ the coefficient to exclude is a functional on inputs
$T^xY^\alpha$ of total jet degree $t+3$ and invariant
$\sum i\alpha_i-x=8-b$. Indeed it equals $t+1$ on
$T^bY_0^{t+1}Y_4^2$ and one on the three length-three inputs with
parameter exponent $b$ and ordinate exponent $t$. It is zero otherwise.
Translation commutes with taking these coefficients and the ordinate
derivative. A forward output $T^lU^\beta$ has the same jet degree
and invariant $|\beta|+\sum i\beta_i-l$ as the input, by the forward
substitution. Thus no other input blocks contribute to the chosen
output rows. All input weights are at most eight, so $0\le x\le b$.
The verifier expands by the binomial formula and expresses the
functional as a rational linear combination of rows with $l<g$.
It checks each input column of the final identity and checks that
every denominator of this identity is below $10^{10}$. The identity
therefore holds in the stated characteristic. All such rows vanish.

Factor over the algebraic closure of the constant field, grouping all
primitive irreducible factors of positive ordinate degree according
to their multiplicity. Write
$$
 K=c(X)\prod_i F_i^{\lambda_i},\qquad
 d_i=\deg_YF_i,\qquad \sum_i\lambda_i d_i=9 .
$$
Each $F_i$ is squarefree over the rational function field, the $F_i$
are pairwise coprime there and all have separable roots because the
characteristic is larger than ten. Put $E_i=\deg_{(1,D)} F_i-d_iD\ge0$.
By additivity of weighted degree,
$\deg c+\sum_i\lambda_i E_i\le e$.

Each $F_i$ is primitive over the coefficient polynomial ring.
At a good site translate the ordinate by $y_s$ and homogenize each
$F_i$ in the ordinate to degree $d_i$. Make a common linear change of
the homogeneous pair $(Y,Z)\mapsto(Y,Z+\theta Y)$, choosing $\theta$
so that all leading coefficients become units. This is possible since
each specialization is nonzero. This change fixes the marked point.
It preserves the two minima in (3) for each polynomial because every
monomial only acquires terms of higher ordinate exponent, and the inverse
does the same. Resultants and discriminants of binary forms are unchanged
under this determinant-one transformation: after splitting into linear
factors they are products of determinants of their coefficient vectors,
squared over unordered distinct pairs for each discriminant.
Whenever the original leading coefficients are units one may use
$\theta=0$.

At one good site split the $F_i$ over an algebraic closure of the
Laurent series field, with valuation normalized by $\nu(T)=1$.
All roots of the translated polynomials are integral. For the roots
$\alpha$ of $F_i$ put
$$
 a_i=\sum_\alpha\min(\nu(\alpha),1),\qquad
 a_i+b_i=\sum_\alpha\min(2\nu(\alpha),1).
$$
Both sums are integers, the minima of $h+t$ and $2h+t$ on the
translated support of $F_i$. Indeed substitute $Y=TZ$ or
$(T,Y)=(T'^2,T'Z)$ and use additivity of the Gauss valuation on
polynomials in $Z$ by multiplying their nonzero initial forms.
Consequently $0\le b_i\le a_i$ and $a_i+b_i\le d_i$. Put
$m=\sum\lambda_i a_i$, $r=\sum\lambda_i(a_i+b_i)$,
$h=\operatorname{ord}_s c$. Applying (3) gives
$m+h\ge4$ and
$$
 g_s\le\min(r+2h+1,m+h+2+{\bf1}_{m+h\ge8}).
$$
In addition, $g_s\ge11$ requires $h\ge1$, since otherwise
$K(s,Y)$ would be nonzero by primitivity.

## Simultaneous pair bounds

The following inequalities sum over good sites only.
$$
 \sum p_s a_i\le d_iD+E_i,\qquad
 \sum(a_i a_j+b_i b_j-{\bf1}_{i=j}a_i)
 \le d_i(d_j-{\bf1}_{i=j})D+(d_j-{\bf1}_{i=j})E_i+(d_i-{\bf1}_{i=j})E_j.                  \tag{4}
$$
For the first, $F_i(X,f)$ is nonzero and has order at least $a_i$
at a selected hit. Average over the chosen words.

For the second, use the resultant of $F_i,F_j$ when $i\ne j$ and
the discriminant of $F_i$ otherwise. These are nonzero. The resultant
has degree at most $d_i d_jD+d_j E_i+d_i E_j$, by its bidegree
$(d_j,d_i)$ in the coefficients and its weight $d_i d_j$ under
$Y\mapsto zY$. For the discriminant the corresponding total coefficient
degree and weight are $2d_i-2$ and $d_i(d_i-1)$.
This gives the diagonal bound. For $d_i=1$ the
diagonal summand vanishes.

Locally each ordered distinct root pair contributes at least the
minimum of the two valuations truncated at one, including both orders
for the discriminant. If $N_i(t)$ counts the roots of valuation at
least $t$, the sum including self-pairs is bounded below by
$\int_0^1 N_i(t)N_j(t)\,dt$. On each half interval the functions
are nonincreasing, so their rectangular product average is bounded
by the average of the product (integrate the product of their
differences at two arguments). Their integrals on the two halves
are $(a_i+b_i)/2$ and $(a_i-b_i)/2$. This gives the lower bound
$a_i a_j+b_i b_j$. The subtracted self-pairs on the diagonal
contribute exactly $a_i$ to this integral.

## Checking the inequalities

Run [the discriminant verifier](../../../scripts/probes/fourth_order_lists/cubic_discriminant.py) with assertions enabled. It includes the integer multipliers.
All tests use exact rational or integer arithmetic.
Each of the 30 partitions of nine lists the multiplicity of every
root of $K$ over an algebraic closure of the rational function field,
once per distinct root. Group equal entries into the pairs
$(\lambda_i,d_i)$ in increasing multiplicity order.

For each partition, the certificate gives multipliers for the
following inequalities, in order.

1. The number of good sites is at most $n$, then $\sum p_s^2\le D+1$.
2. The first inequalities of (4) in index order.
3. The second inequalities of (4) in lexicographic order on $i\le j$,
   omitting trivial degree-one diagonals.
4. The content bound $\sum h\le E-\sum_i\lambda_i E_i$.
5. The two inequalities of (2) in order.
6. The total hit count bounds of (1).

The verifier adds 500 to the first and content multipliers to cover
rounding. All except the last multiplier are nonnegative.
Write $M=10^7$. The local combination of left-hand sides plus
$Mh-Mp_sg_s$ is a quadratic in $p_s$. The verifier enumerates all
integer $a_i,b_i$ with $0\le b_i\le a_i$ and $a_i+b_i\le d_i$,
the orders $0\le h\le12$, and all feasible contact orders under
the displayed necessary conditions. It checks both endpoints and
any interior minimum on $[0,1]$. For $h>12$ the upper bound on
$g_s$ grows by one at each step, so the bound extends: when $g_s$
also increases by one above the previous maximum the indicators in
(2) are unchanged and $Mh-Mp_sg_s$ cannot decrease. For any
unchanged contact, increasing $h$ also preserves the inequality.

For clarity about the excess bookkeeping, write $c_0$ for the content
multiplier and $z_i$ for the coefficient of $E_i$ from (4). The
verifier checks $z_i\le(c_0+M)\lambda_i$. Consequently
$$
 (c_0+M)\sum h + \sum_i z_i E_i \le (c_0+M)e .
$$
Equivalently, sum the local inequalities without the content term,
move $(c_0+M)\sum h$ to the right, and use this bound together with
(4). We obtain $M\sum_{\rm good}p_sg_s$ bounded above by the
zero-excess costs of the other inequalities plus $(c_0+M)e$.
After comparison with (1), at most $c_0 E$ remains from the excess.
Use the sign of the final multiplier to choose the upper or lower
hit count bound. The verifier uses both extremes of the agreement
interval conservatively. The contradiction has at least 11,817,779
units to spare after division by $M$. This proves the claim.

For the quadratic support, the original small-excess threshold
$e_*=\Gamma+8+3D-2A-8$ from [cubic variation](cubic-variation.md)
still allows Middle. Between $e_*$ and $E$ use the allowance
$\gamma-U$ and degree excess $e_*$. Above $E$ use the ordinary
allowance $\gamma$ and excess $E$. The latter also covers every
$d\ge13$ with $\mu\ge40$ since $E=D$. All paths use just one
exception reserve of $n^2$ at this deletion.
