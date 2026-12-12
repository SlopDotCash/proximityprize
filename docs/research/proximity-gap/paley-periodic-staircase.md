# A periodic staircase bound for integer Paley sums

The absolute sum of a lift in the [projective Reed–Solomon lattice](paley-integral-rs.md) controls its largest coordinate **after doubling and reducing modulo $p$**. This gives a Littlewood-type lower bound and rules out the square-root alternative in the [rounding argument](paley-integral-concentration.md) for every fixed absolute sum budget.

The key is to apply a [staircase Schur polynomial](paley-staircase.md) directly to the signed columns, with repetitions for integer coefficients. Its degree can be large, but its determinant uses elementary symmetric polynomials of indices less than $p$. This makes its local order sensitive to the sign sum modulo $p$. We prove the multiplicity estimate in independent variables before identifying any copies.

## Statement

Let $p$ be an odd prime, $d=(p-1)/2$, $I=\mathbb F_p\cup\{\infty\}$. Let $\Lambda_p$ be the set of integer lifts of evaluations of homogeneous binary forms of degree $d$ over $\mathbb F_p$ at $(t,1)$ and $(1,0)$. Use $\chi(0)=0$ and the symmetric matrix
$$
 C_{t,u}=\chi(t+u),\qquad C_{\infty,u}=C_{u,\infty}=1
 \quad(t,u\in\mathbb F_p),\qquad C_{\infty,\infty}=0.
$$
For $f\in\Lambda_p$ put $L=\sum_i|f_i|$, let $y_i\in[-d,d]$ represent $2f_i\bmod p$ and put $M=\max_i|y_i|$. Write $H_N=\sum_{j=1}^N1/j$, including $H_0=0$. Then
$$
                 \boxed{\quad 4L\ \ge\ (p-8L/p)H_{\lceil M/2\rceil}.\quad}       \tag{1}
$$

Consequently if $K\ge1$, $p\ge16K$ and $L\le Kp$, then
$$
 f=(pv+Ca)/2,\qquad v,a\in\mathbb Z^I,\qquad
 \|v\|_1\le4K,\quad \|a\|_\infty\le2K,\quad \|a\|_2^2\le4K e^{8K}.             \tag{2}
$$
Here $v$ is the coordinatewise nearest integer to $2f/p$ and $a=Cy/p$. For every fixed $K$ and all sufficiently large $p$, one can replace the last bound by $12K^2$ using the fourth moment. Thus both vectors have bounded support. The proof of (1) and (2) uses only algebra and an elementary summation. The fourth-moment refinement uses a complete character estimate.

We will prove a more precise inequality. Let $x\in\Lambda_p$ be any centered lift, so $|x_i|\le d$. For an integer $2\le r\le d+1$ such that $\max |x_i|\ge r-1$, put
$$
 R_i=r-\mathbf1_{\{x_i\not\equiv r\bmod 2\}},\qquad
 o_r=\#\{i:R_i=r-1\}.
$$
Then
$$
 \boxed{\quad
 \sum_{i\in I}\min(x_i^2,R_i^2)\ \ge\ pr+(2r-1)(r-o_r).
 \quad}                                                                    \tag{3}
$$
There is no bound on the number of summands in a representation of $x$ as an integer sum of columns.

## Integer columns and the staircase

We recall the lattice identity. Distinct finite columns have finite inner product $-1$ by summing the character of $(t+u)/(t+v)$ off its pole. Adding the last row gives zero. Every finite column sums to zero on finite sites and each column has squared norm $p$, so $C^2=p\,\mathrm{Id}$. By Euler's criterion the columns modulo $p$ evaluate the forms $(X+uY)^d$ and $Y^d$. Any two degree-$d$ evaluations are orthogonal in the field. Indeed their product on finite points sums to the negative of its coefficient of $X^{p-1}$ after setting $Y=1$, which the point at infinity restores. Hence $Cx/p$ is integral for $x\in\Lambda_p$ and $x=C(Cx/p)$. In particular $\Lambda_p=C\mathbb Z^I$.

For variables $z=(z_1,\ldots,z_N)$ write $\prod(1+z_i U)=\sum_j e_j U^j$, with $e_j=0$ for $j<0$. Define
$$
                  S(z)=\det(e_{r-2i+j})_{1\le i,j\le r-1}.
$$
Every nonzero term has degree $r(r-1)/2$. The largest index in any entry is $2r-3\le p-2$. Adding a zero variable leaves $S$ unchanged. Adding a pair $b,-b$ replaces $e_j$ by $e_j-b^2e_{j-2}$, which subtracts $b^2$ times row $i+1$ from row $i$ simultaneously, with the extra final row zero. The determinant again stays unchanged.

For $N\ge r-1$ the following alternant identity holds up to sign, with $V(z)=\prod_{i<j}(z_j-z_i)$,
$$
 V(z)S(z)=\pm\det(z_i^k)_{1\le i\le N,\ k\in E},\quad
 E=\{0,\ldots,N-r\}\ \cup\ \{N-r+2,N-r+4,\ldots,N+r-2\}.                 \tag{4}
$$
The first block is empty when $N=r-1$. To verify (4), in the space of polynomials of degree at most $N+r-2$ use the columns $Z^k$ for $k\in E$ followed by $Z^{j-1}\prod_i(Z-z_i)$ for $1\le j<r$. In the monomial basis, expand the determinant along the first $N$ columns. The omitted indices are $N-r+2i-1$ for $1\le i<r$, so the remaining entries are $(-1)^{r-2i+j}e_{r-2i+j}$, giving $\pm S$. Now take evaluations at the $z_i$ followed by coefficients of degrees $N$ through $N+r-2$. This linear map has determinant $V(z)$. Applied to the columns, the upper right block vanishes and the lower right block is unit triangular. This proves the polynomial identity even in positive characteristic.

## Periodic multiplicity at a signed specialization

Start at a point with $g$ positive ones, $e$ negative ones and $k$ zeros. Perturb each variable independently about its value. Give the increments at nonzero sites weight one and the increments at zero sites weight $d$. The weighted order of a polynomial is the smallest weight of a monomial with nonzero coefficient in this expansion, with order $+\infty$ for the zero polynomial. Weighted orders add under products because the lowest homogeneous parts multiply in a polynomial domain.

Let $w\in[-d,d]$ be the centered representative of $g-e\bmod p$ and put $R=r-\mathbf1_{\{w\not\equiv r\bmod 2\}}$. We claim
$$
            \operatorname{ord} S\ \ge\ \frac{(R^2-w^2)_+}{4},
       \qquad S\ne0\text{ at this point if }|w|\ge r-1.                    \tag{5}
$$

**Changing the counts.** Replace $g,e$ by arbitrarily large $g',e'$ with $g'\equiv g$, $e'\equiv e\bmod p$ and $g'-e'=w$. This is possible by adding nonnegative multiples of $p$ separately. Leave the $k$ zero variables as they were. Specializing the new increments to zero exactly recovers every $e_j$ used in $S$, including its entire dependence on the old increments. In fact each batch of $p$ new constant signs multiplies the generating function by $1+U^p$ or $1-U^p$ in characteristic $p$. Thus a lower bound on order at the enlarged point implies the same bound at the original point, and the values agree.

**Nonvanishing.** At the enlarged point delete opposite pairs and zeros. The remaining $B=|w|$ signs coincide. For $B\ge r-1$, apply (4) with $N=B$ at all ones, using homogeneity for all minus ones. To see nonvanishing, substitute $z_i=1+T u_i$ with distinct $u_i\in\mathbb F_p$. The coefficient of $T^{\binom B2}$ in the alternant is
$$
                  V(u)\det\bigl(\tbinom{k}{j}\bigr)_{0\le j<B,\ k\in E}.
$$
This follows by expansion, since repeated exponents of $u_i$ give zero determinant and the least sum of distinct exponents is $\binom B2$. The displayed binomial determinant is a Vandermonde in the distinct $k$ divided by $\prod_{j<B}j!$. It is nonzero since $k\le B+r-2<p$. Dividing by the leading coefficient $V(u)$ of the original Vandermonde proves the assertion.

**Order at the enlarged point.** Take $N=g'+e'+k$ with $g'+e'\ge r$. Expand the alternant in (4) along the $k$ rows at zero. If they use exponents $b_1<\cdots<b_k$, write
$$
          m=\sum_{j=1}^k(b_j-(j-1))\ge0.
$$
Their determinant has weight at least $d(\binom{k}{2}+m)$. Let $A,B$ count the even and odd exponents in the remaining columns. The determinant on the nonzero rows has order at least $\binom A2+\binom B2$. Indeed expand each even power of $z$ in powers of $z^2-1$, and each odd power in $z$ times those powers. In each group equal exponents give identical columns, and $z^2-1$ vanishes to order at least one at both signs.

For the initial choice $b_j=j-1$ we have $|A-B|=R$. To check this, the even count minus odd count in all of $E$ is $r$ if $N\equiv r\bmod2$ and $1-r$ otherwise, by (4). The first $k$ exponents are available because $N-r\ge k$. Removing them subtracts zero for even $k$ and one for odd $k$, and $N-k\equiv w\bmod2$. In general at most $m$ of the $b_j$ can differ from $j-1$, changing this imbalance by at most $2m$. Thus $|A-B|\ge(R-2m)_+$.

The Vandermonde has weighted order exactly $d\binom k2+\binom{g'}2+\binom{e'}2$ from pairs with equal initial values. Subtracting this from the lower bound for each term of the alternant gives at least
$$
    dm+\frac{(A-B)^2-w^2}{4}
       \ \ge\ dm+\frac{(R-2m)_+^2-w^2}{4}
       \ \ge\ \frac{R^2-w^2}{4}.
$$
For the last step, $R\le d+1$. If $1\le m\le R/2$, then $R^2-(R-2m)^2=4m(R-m)\le4md$. For $m>R/2$ use $R\le2d$, and $m=0$ is immediate. The order is also nonnegative. This proves (5), including arbitrary numbers of coincident zero sites.

## The projective degree budget

Write $x=Cc$ with integral $c$. For each $u$ take $|c_u|$ copies of $\operatorname{sgn}(c_u)(X+uY)^d$ for finite $u$ and of $\operatorname{sgn}(c_\infty)Y^d$ at infinity. Substitute these forms in $S$. The result is homogeneous of degree $d r(r-1)/2$ unless it vanishes identically. At each projective point the initial variables are signs and zeros with sum congruent to $x_i$, and all increments at a zero have order at least $d$ in a local coordinate. Hence (5) gives local order at least $(R_i^2-x_i^2)_+/4$, including at infinity. Identifying copies cannot reduce this lower bound. At a point where $|x_i|\ge r-1$, (5) also proves the composed polynomial is nonzero.

The sum of orders over the projective line is bounded by the homogeneous degree, by divisibility by the distinct linear factors. Therefore
$$
       \sum_i(R_i^2-x_i^2)_+\le (p-1)r(r-1).
$$
Subtracting from $\sum_i R_i^2=(p+1)r^2-(2r-1)o_r$ proves (3).

## Summing the even widths

Take $x=y$ with $y_i\equiv2f_i\bmod p$ centered. Then $\|y\|_1\le2L$. Each odd $y_i$ requires $|f_i|\ge p/4$, since smaller values give $y_i=2f_i$. For even $r$ this gives $o_r\le4L/p$. Put $N=\lceil M/2\rceil$. Every $r=2j$ with $1\le j\le N$ satisfies $r-1\le M$ and $r\le d+1$. By (3),
$$
             \sum_i \min(1,y_i^2/r^2)\ \ge\ \frac{p-8L/p}{r}.
$$
For any $b\ge0$, the nonincreasing summand satisfies
$$
 \sum_{j=1}^\infty\min(1,b^2/(2j)^2)
 \ \le\ \int_0^\infty\min(1,b^2/(2t)^2)\,dt=b.
$$
Summing the lower bounds first over $j$, then using the upper bound on each coordinate, yields $(p-8L/p)H_N/2\le\|y\|_1\le2L$. This proves (1) also when $M=0$.

For the original lift, $v=(2f-y)/p$ has $\|v\|_1\le4L/p$. Also $a=Cy/p$ is integral with $Ca=y$ and $\|a\|_\infty\le2L/p$. Under the assumptions of (2), (1) gives $\log(N+1)\le H_N\le8K$, so $M\le2e^{8K}$. Consequently
$$
                   h:=\sum_i a_i^2=\frac1p\sum_i y_i^2\le 2KM\le4K e^{8K}.
$$
This removes the possible unbounded branch for each fixed $K$. Moreover $\sum_i v_i$ must be even for all sufficiently large $p$ at fixed $K$. Indeed $a=2Cf/p-Cv$, so an odd sum of $v_i$ forces $a$ to be odd outside the reflection of the support of $v$, contradicting the bound on $h$. It follows that $a_{-i}\equiv v_i\bmod2$ with $-\infty=\infty$.

For the refinement, if $h>0$, Hölder and the [fourth moment estimate](paley-integral-concentration.md#the-gap-in-squared-lengths) give
$$
             \frac{p h^3}{4K^2}\le\sum_i y_i^4\le3p h^2+21\sqrt p\,h^4.
$$
The upper estimate follows by expanding $Ca$, pairing the all-even multiplicities and bounding the other terms by the squarefree character estimate of degree at most four. Thus $h\le12K^2+84K^2h^2/\sqrt p$. The bound in (2) makes the last term $o_K(1)$, so integrality yields $h\le12K^2$ for sufficiently large $p$ at fixed $K$.

## A signed case in Lean

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PaleyLittlewood.lean) gives an independent finite-row version using the existing signed determinant. For $2m$ distinct finite columns with arbitrary signs, $2m\le(p+1)/2$, let $W_t$ be their signed sum. For $1\le k<m$, `truncated` proves
$$
        \sum_{t\in\mathbb F_p}\min(W_t^2,(2k)^2)\ge (p-4m)2k.
$$
Subtract the positive-part budget at width $m-k$ from four times the exact central multiplicity. The minority correction drops by at most $k^2$. For each dyadic threshold $t$ use
$$
       \min(b^2,t^2)/t \le 6b^2/(b+t)-6b^2/(b+2t)\qquad (b\ge0).
$$
This telescopes at $b=|W_i|$ and gives `signed_absolute_sum`,
$$
              6\sum_{i\in\mathbb F_p}|W_i|\ge n(p-4m)
       \qquad\text{whenever } 2^j<m\text{ for every }0\le j<n .
$$
The periodic assertion for all integer lifts above remains a written result.

## Verification and consequences

The [finite verifier](../../../scripts/probes/probe_paley_periodic.py) checks (3) for all words at $p=3,5,7$ and 1,000 words at each of six larger primes, for a total of 96,586 thresholds. It separately expands the repeated-column determinants at finite rows and infinity. All 3,936 local tests through $p=17$ satisfy (5), including cases where centering changes the parity. It also checks 110,880 examples of the [exact offsets near twice the prime](paley-lee-gaps.md).

~~~sh
python3.12 -B scripts/probes/probe_paley_periodic.py
~~~

## Scope

The bounds apply to arbitrary lifts and do not presume any Paley discrepancy estimate. For example, take $x=Cc$ with $c$ supported on $n$ sites with signs, $2n\le d$. Now $y=2x$ and $\|x\|_\infty\ge\sqrt{pn/(p+1)}$ by orthogonality. Equation (1) forces $\|x\|_1\gg p\log n$ as $n$ grows. To prove the [discrepancy criterion](paley-integral-rs.md#a-formulation-with-no-character-sums) one still needs cancellation on arbitrary prescribed subsets even for lifts with absolute sums much greater than $p\log p$. This is a written proof and does not provide that estimate.
