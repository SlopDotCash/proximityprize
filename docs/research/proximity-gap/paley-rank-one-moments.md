# One degree of slack in every character order

Let $p$ be prime, $r\ge2$ divide $p-1$ and $d=(p-1)/r$. Suppose
$A,B\subset\mathbf P^1(\mathbb F_p)$ are disjoint sets of cardinalities
$m+1,n+1$, with $3\le m\le n$. Assume the matrix of bracket powers
$([v,u]^d)_{u\in A,v\in B}$ has rank one. Define $s=d-1-mn$.

**Claim.** The complete list for $s\le1$ is

| $s$ | $(p,r,m,n)$ |
|---|---|
| 0 | $(41,4,3,3), (61,6,3,3), (73,2,5,7)$ |
| 1 | $(23,2,3,3), (29,2,3,4), (37,2,4,4)$ |

Consequently $mn\le d-3$ outside these six tuples. The
[equality analysis](paley-rank-one-equality.md) proves $s\ge0$ and
settles the first row. The [quadratic classification](paley-rank-one-slack.md)
settles the second row for $r=2$. Here we exclude $s=1$ for every $r\ge3$.

This is a written argument with an [exact polynomial calculation](../../../scripts/probes/probe_paley_rank_one_moments.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneMoments.lean)
checks the two local elimination identities, the singularity implication
for the summed equations and the prime exclusion from the two computed
integers. The interpolation, residue formulas and integer resultants
are outside those checks.

## Why sum over the roots?

Solving for Taylor coefficients one at a time can require division by a
parameter that vanishes in some characteristics. Instead, take the first
few coefficients of **the target** as variables. The interpolation identity
recovers the source coefficients without such divisions. Summing polynomial
equations over all targets then leaves a small number of unknown moments.
Consistency forces two determinants to vanish even when their ranks drop
by more than one. The fourth Taylor comparison gives a third determinant
on the diagonal, where exchanging the sets supplies no extra equation.

## Differential equations

Suppose $s=1$ and $r\ge3$, so $p=r(mn+2)+1$. In particular $p>41$.
Indeed $mn\ge12$ suffices, and the only smaller product is nine,
giving $p=11r+1$ with $r=3$ impossible. Put
$$
 a=m+1,\quad b=n+1,\quad L=ma,\quad V=nb,\quad c=1+1/r=-mn-1
$$
where the last equality is in the field. As in the
[homogeneous interpolation](paley-rank-one-slack.md#choosing-coordinates),
write the two interpolants as $RQ^m,SP^n$ with $P,Q$ the locators of $A,B$.
The residuals $R,S$ are linear and avoid $B,A$ respectively. At a finite
target $v$ we have
$$
 [z^j]\frac{R(v+z)}{R(v)}
 \left(\frac{Q(v+z)}{zQ'(v)}\right)^m
     =c_j[z^j]\frac{P(v)}{P(v+z)},\qquad
 c_j=\frac{(c)_j}{(m+1)_j},\qquad 0\le j\le4.                       \tag{1}
$$
Here the factorials rise. The binomial ratio gives the numerator
parameter $1-d=c$ in place of $3/2$. All required coefficients are units
since $d+m-1<p$ and the numerator factors begin at $-mn-1$ and end at
$2-mn$. The same calculation works when a source is at infinity since
it contributes a constant to the interpolant in the affine chart.
We also have (1) with the sets exchanged.

The two residual roots are distinct. Otherwise send their common root to
infinity. Both locators then have full degree. The first comparisons at
the roots of each locator imply that $LPQ''+2cP'Q'+VP''Q$ vanishes at
every root of $PQ$. Its degree is below $\deg(PQ)$, but its leading
coefficient for monic locators is $2ab(mn+c)=-2ab\ne0$.

Normalize instead by $R=1,\ S=X$ up to scalars. Then $P(0)\ne0$ and
$\deg Q=b$. A root of $Q$ at zero and a root of the homogeneous $P$
at infinity are allowed. Define
$$
 \begin{aligned}
 E_2&=X(LPQ''+2cP'Q'+VP''Q)+2bP'Q,\\
 E_3&=X^2(PQ'''+B_1P'Q''+CP''Q'+DP'''Q)+G(XP''-P')Q,\\
 B_1&=\frac{3(c+1)}{m+2}-\frac{3(m-1)c}{2L},&
 C&=\frac{3c(c+1)}{L(m+2)},\\
 D&=-\frac{V(3mn+2n+1)}{2L(m+2)},&
 G&=-\frac{3V}{m(m+2)} .
 \end{aligned}                                                       \tag{2}
$$
Then $E_2=E_3=0$. Both degrees are at most $\deg P+\deg Q-1$.
For $E_2$, use the first comparisons at each finite root. For $E_3$ at
a target use the first two comparisons. After dividing by $X^2 P Q'$
at a nonzero target and multiplying by $4L(m+2)$, the cancellation is
the Lean lemma `target`. A target at zero is automatic.

At a finite source $u$, write $q=Q'/Q,\ z_2=Q''/Q,\ f=P''/P'$,
$g=P'''/P',\ t=1/u$. The reversed residual adds the factor $1+tz$.
The first two comparisons give
$$
 \begin{aligned}
  Vf+2cq+2bt&=0,\\
  4V(n+2)g+3V(n-1)(n+2)f^2+12V(n+2)tf-24c(c+1)q^2+12c(c+1)z_2&=0 .
 \end{aligned}
$$
Differentiating $E_2/X$ and dividing by $P'Q$ gives
$$
    (L+2c)z_2+(V+2c)fq+Vg+2bt(f+q)-2bt^2=0 .
$$
The Lean lemma `source` combines these three identities to give
$4L(m+2)E_3/(X^2P'Q)=0$. This proves (2) in both orientations.

## Seven moment coordinates

At each nonzero target $v$ use $X=v(1+z)$ and write
$$
 \begin{aligned}
 P_*&=P(X)/P(v)=1+\sum_{i\ge1}p_i z^i,\\
 Q_*&=Q(X)/(vQ'(v))=z+u z^2+t z^3+\ell z^4+w z^5+O(z^6).
 \end{aligned}
$$
If zero is a target assign $u=t=\ell=w=0$ there.
From (1) the coefficients of $1/P_*$ through order four are
$[z^j]\,(Q_*/z)^m/c_j$. Thus the $p_i$ through order four are
polynomials in $u,t,\ell,w$ of respective weights $i$ for weights
$1,2,3,4$. Apply (2) with $P_*,Q_*,1+z$ in place of $P,Q,X$ and take
derivatives in $z$. This is legitimate because the powers of $X$ in
each operator exactly compensate for the different derivative orders.
Define
$$
 e=[z]E_2,\qquad f=[z^2]E_2,\qquad g=[z]E_3,\qquad h=[z^3]E_2 .
$$
These vanish pointwise and have weights at most $2,3,3,4$ respectively.
At the possible zero target the same polynomials vanish by substituting
$P_*=1,Q_*=z$.

Let sums run over $B$. For $u_1=u,u_2=t,u_3=\ell,u_4=w$, Lagrange
interpolation gives
$$
 \sum u_i=\frac{b(b-1)\cdots(b-i)}{(i+1)!}.
$$
Indeed $u_i(v)=v^i Q^{(i+1)}(v)/((i+1)!Q'(v))$. Two further relations are
$$
 \begin{aligned}
 \sum(24ut-8u^3+12u^2)&=V^2,\\
 \sum(36t^2+48u\ell-24u^2t+48ut)&=V^2(n-1).
 \end{aligned}                                                       \tag{3}
$$
For these take residues of $X^3(Q''/Q)^2\,dX$ and
$X^4 Q''Q'''/Q^2\,dX$. At $v\ne0$ the first two terms of
$v^2Q''/Q$ are $2u/z+6t-2u^2$, and those of $v^3Q'''/Q$
are $6t/z+24\ell-6ut$. At zero the powers of $X$ kill any residue.
At infinity the residues are the negatives of the two right sides.

Use the first line of (3) to substitute
$\sum u^3=3\sum ut+\tfrac32\sum u^2-V^2/8$.
Every summed row below is now linear in
$$
       1,\quad \sum u^2,\quad \sum ut,\quad \sum u\ell,\quad
       \sum t^2,\quad \sum u^2t,\quad \sum u^4 .
$$
Write $E$ for the second line of (3), subtracting the right side
**once**. Define three determinants of coefficient matrices, using
the listed order of rows and the first three or all seven coordinates.
$$
 \begin{aligned}
 D_J&=\det(e,ue,f),\\
 D_I&=\det(e,ue,te,u^2e,uf,ug,E),\\
 D_K&=\det(e,ue,te,u^2e,uf,ug,h).
 \end{aligned}
$$
The first three rows used for $D_J$ involve only the first three
coordinates by weight. Each determinant is zero because the moment
vector is a kernel vector with first coordinate one. The lemma
`moment_det` implements this implication. We only need $D_K$ for $m=n$.

## Two integer obstructions

Here are the precise polynomial operations in the
[probe](../../../scripts/probes/probe_paley_rank_one_moments.py).
Normalize the first two determinants by
$$
 J=\frac{2n^2(mn-1)(mn+1)^6 D_J}{(m+1)^3(n^2-1)(m-1)},\qquad
 I=-\frac{n^4(m+2)(mn-1)(mn+1)^9 D_I}{2(m+1)^5(n^2-1)(m-1)} .
$$
They are integer polynomials of bidegrees $(8,8),(14,16)$. Every
removed factor is a unit by $p=r(mn+2)+1$. Exchanging the sets
and inverting the coordinate restores $R=1,S=X$. Hence $J,I$
vanish also with $m,n$ exchanged.

For unequal sides write $S=m+n,\ q=mn$. For $W=J,I$ set
$$
 W_+=W(m,n)+W(n,m),\qquad W_-=\frac{W(m,n)-W(n,m)}{m-n}
$$
as integer polynomials in $S,q$. They all vanish since $m-n$ is a unit.
With $\operatorname{Res}$ denoting the polynomial resultant put
$$
 \begin{aligned}
 H&=\frac{\operatorname{Res}_S(J_+,J_-)}
 {2^{22}q^7(q-1)^2(q+1)^{11}(q+2)(q+4)^2(2q+5)^2},\\
 Y&=\operatorname{Res}_S(J_+,I_+),\qquad Z=\operatorname{Res}_S(J_-,I_-).
 \end{aligned}
$$
The denominator divides exactly over the integers and is a unit at the
given sizes, since $p>2q+5$. The three degrees in $q$ are $20,111,88$.
A common root forces $p$ to divide
$$
 \gcd\bigl(|\operatorname{Res}_q(H,Y)|,|\operatorname{Res}_q(H,Z)|\bigr)
       =2^{1293}3^{209}5^{34}7^4 11^3 13^4 19^7 31^2\cdot41 .
$$

For equal sides put $m=n=x$ and $U=(x-1)(x^2-x+2)$. Set
$$
 J_d=J(x,x)/U,\quad I_d=I(x,x)/U,\quad
 K_d=\frac{15x^5(x+2)(x^2-2)(x^2+1)^{11}D_K(x,x)}
              {U(x-1)(x+1)^5}.
$$
These are integer polynomials of degrees $13,27,36$. Again all factors
are units by size. The fourth comparison eliminates the large prime
factors that persist in the first resultant alone. A common root
forces $p$ to divide
$$
 \gcd\bigl(|\operatorname{Res}_x(J_d,I_d)|,
           |\operatorname{Res}_x(J_d,K_d)|\bigr)
       =2^{164}3^{40}5\cdot13^2 19\cdot23\cdot29\cdot37\cdot41 .
$$
Both conclusions contradict $p>41$. Only necessity of vanishing of
the integer resultants is used, so degree drops after reduction do
not create exceptions.

The restriction to exact rank one is essential to (1). The degree
bound by itself says nothing about cancellation on arbitrary rectangles
of area well below $d$.
