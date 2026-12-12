# An identity for every signed Paley interpolation determinant

Can all widths be coupled without replacing the entries by their absolute values? They have a common factorization over the polynomial ring. A staircase Schur polynomial determines which high-bias rows are charged. For smaller biases there is a second effect. The degrees skipped by the Euclidean algorithm on two locators give the **exact** extra charge, which can be nonzero even at a balanced row.

## Notation and statement

Use the [signed determinant](paley-signed-square-root.md#the-determinant-survives-arbitrary-signs) over an odd prime field. Put $d=(p-1)/2$, take $a$ distinct sites $u$ with $2\le a\le d+1$ and arbitrary signs $w_u$. Write
$$
 \begin{aligned}
 c_u&=1/\prod_{v\ne u}(u-v),\quad D=d+a-2,\quad
 \tau_x=\det\left(\sum_u c_u w_u(T+u)^{D-i-j}\right)_{0\le i,j<x},\\
 P&=\prod_u(T+u),\quad H=T^p-T,\quad z_u=w_u(T+u)^d,\quad
 m=\lfloor a/2\rfloor,\quad r=a-2x .
 \end{aligned}
$$
Write $S_h$ for the Schur polynomial with partition $(h,h-1,\ldots,1)$, and set $S_h=1$ for $h\le0$. The empty determinant $\tau_0$ is one. For $0\le x\le m$ we have
$$
  \boxed{\ H^{\lfloor r^2/4\rfloor}\tau_x
               =(-1)^{m-x}P^{m-x}\tau_m S_{r-1}((z_u)_u).\ }          \tag{1}
$$
There is no unknown scalar in (1).

At $t\in\mathbb F_p$ put $W=\sum_u z_u(t)$, $\zeta=\mathbf1_{-t\in A}$ with $A$ the site set, and $e=(a-\zeta-|W|)/2$. Then
$$
   S_{r-1}((z_u(t))_u)\ne0\quad\Longleftrightarrow\quad e\le x,
   \qquad
   \operatorname{ord}_t\tau_x=(x-e)(a-\zeta-x-e)\quad(e\le x).        \tag{2}
$$
In fact put $v_u=1/(t+u)$ on the nonzero sites and form the two monic polynomials with roots $v_u$ in the majority and minority sign classes of $z_u(t)$, respectively. Run the Euclidean algorithm on the two polynomials, starting with the larger degree. Record all degrees of nonzero polynomials including both initial ones and the final constant. If $l$ is the largest recorded degree at most $x$ and $h$ the smallest at least $x$, then
$$
                       \operatorname{ord}_t\tau_x=(x-l)(h-x).         \tag{3}
$$
This includes the case of a tie, either ordering, and the case of an empty minority. In particular the high-bias formula is the last interval of a full profile.

## A determinant of two blocks

Work in $\mathbb F_p(T)$ and now use $v_u=1/(T+u)$. Put $Q(X)=\prod_u(X-v_u)$. The two identities behind the factorization are
$$
    z_u^2=1+Hv_u,\qquad
    c_u(T+u)^{a-2}=\frac{(-1)^{a-1}}{P Q'(v_u)}.
$$
The second follows by expanding each difference $v_u-v_b$. Let $V(v)$ denote the Vandermonde determinant with powers in increasing order. Form the determinant $K$ with rows indexed by $u$ and columns
$$
    1,v,\ldots,v^{a-x-1},\quad z,zv,\ldots,zv^{x-1}.
$$
On dividing by $V(v)$, the last $x$ columns contribute the top $x$ coefficients of the polynomials interpolating $z v^j$ on the $v_u$. Reverse these $x$ coefficient rows. They can now be changed by a unit triangular operation to the moments $\sum_u z_u v_u^{i+j}/Q'(v_u)$, $0\le i<x$. Indeed this is the top coefficient after multiplying the interpolant by $X^i$ and reducing modulo $Q$, so the coefficient of degree $a-1-i$ enters with coefficient one and only higher degrees also occur. Hence
$$
         K/V(v)=(-1)^{\binom x2+(a-1)x}P^x\tau_x .
$$

Replace $v$ by $(z^2-1)/H$ in each block. Triangular operations give the even powers $0,2,\ldots,2(a-x-1)$ and odd powers $1,3,\ldots,2x-1$ of $z$, at the cost $H^{-\binom{a-x}2-\binom x2}$. Ordering the columns takes $x(a-x-1)-\binom x2$ inversions. The sorted alternant divided by $V(z)$ is exactly $S_{r-1}(z)$ by the alternant definition. Moreover $V(v)=H^{-\binom a2}V(z)\prod_{u<b}(z_b+z_u)$ in any fixed ordering of the sites. Thus
$$
             P^x\tau_x\prod_{u<b}(z_b+z_u)=(-1)^x H^{x(a-x)} S_{r-1}(z).
$$
The factors are nonzero rational functions since distinct sites have distinct $z_u^2$. Taking the ratio to width $m$ gives (1), since $m(a-m)-x(a-x)=\lfloor r^2/4\rfloor$.

## Specialization to signs

The staircase polynomial is stable under deleting a zero variable and under deleting a pair $z,-z$. For a zero this follows by expansion in the lowest column of the alternant. For an opposite pair, the sum and difference of the two rows separate the even and odd blocks. In each block replace powers other than the lowest by their difference with $z^2$ times the preceding power, proceeding downwards. Expand along the paired rows. The factors at the other variables are exactly their differences of squares with $z^2$, cancelling the corresponding Vandermonde factors. The result has the same staircase with two fewer variables. If the number of remaining variables is below the height, the result is zero. At the last two boundary sizes this follows directly from the all-even alternant at height equal to the number of variables minus one, and from extracting one power of every variable at height equal to the number of variables. These are polynomial identities, so repeated specializations are allowed.

The remaining $b=|W|$ variables are all equal up to a common sign. For height $k=r-1>0$ the value is zero if $b<k$. For $b\ge k$ the all-ones value, with $\lambda=(k,k-1,\ldots,1,0,\ldots,0)$ of length $b$, is
$$
                     \prod_{i<j}\frac{\lambda_i-\lambda_j+j-i}{j-i}.
$$
For example this follows by taking the ratio of the first nonzero Vandermonde coefficients when the variables tend to one, using the falling-factorial determinant over the rationals and then reducing. Every numerator is between one and $a+r-2\le p-1$. The all-minus-ones value differs only by the homogeneous sign. As $b=a-\zeta-2e$, the condition $b\ge r-1$ is equivalent to $e\le x$ including $\zeta=1$. The [central order theorem in Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedSquareRoot.lean) gives $\operatorname{ord}_t\tau_m=\lfloor W^2/4\rfloor$. Taking orders in (1) and using the simple roots of $H,P$ proves (2).

## Proof for the entire profile

At a fixed field shift let $V_E,V_G$ denote the minority and majority locators, of degrees $e,g$, with $e+g=a-\zeta$. For moments put
$$
 L(X^i)=\sum_{t+u\ne0}c_u w_u(t+u)^D v_u^i,
              \qquad v_u=1/(t+u).
$$
There is a nonzero constant $\kappa$ such that $L(f)=\kappa\sum z_u(t) f(v_u)/(V_EV_G)'(v_u)$ on these sites. This is the preceding reciprocal difference formula. When $-t$ is a site, omitting it divides the Lagrange denominator by $t+u$, precisely the change in the size exponent.

For any two consecutive distinct recorded degrees $n<h$ there is a monic polynomial $Q_n$ of degree $n$ such that
$$
         L(X^iQ_n)=0\ (0\le i<h-1),\qquad L(X^{h-1}Q_n)\ne0.          \tag{4}
$$
For $h=g>e=n$ take $Q_n=V_E$ and use Lagrange interpolation on $G$. For $h\le e$ take the monic remainder of degree $n$ following the polynomial of degree $h$. It satisfies
$$
              Q_n\equiv U V_G\pmod {V_E},\qquad \deg U=e-h .
$$
Indeed the first such remainder has constant $U$. At each step the quotient degree is the drop in degrees and the term from multiplying by this quotient strictly dominates the earlier coefficient of $V_G$. For $i\le h-1$, the degree of $X^iQ_n$ is at most $e+g-2$, so the constant-sign part of $L$ vanishes. Up to a nonzero scalar the remainder of the moment is
$\sum_{u\in E} v_u^i U(v_u)/V_E'(v_u)$, proving (4).

It remains to translate these gaps into orders. Fix $n<x\le\min(m,h)$ and suppose $\tau_n(t)\ne0$, starting with $n=0$. Put $N=D-x+1$. In the [Wronskian representation](paley-signed-square-root.md#the-determinant-survives-arbitrary-signs) the column indexed by $X^k$ corresponds to the polynomial
$$
     f_k(Y)=\sum_u c_u w_u(t+u)^{x-1-k}(Y+u)^N
                   \qquad (0\le k<x).
$$
These powers give a constant invertible change of the column basis. Its $i$-th derivative at $t$ divided by the falling factorial $[N]_i$ equals $L(X^{i+k})$ for $0\le i\le h-1$. Indeed the omitted zero site contributes nothing, since in its presence $h-1\le a-2<N$.

Use the basis $1,\ldots,X^{n-1}, Q_n,XQ_n,\ldots,X^{x-n-1}Q_n$. The first $n$ columns have pivot orders $0,\ldots,n-1$ by the nonzero minor. By (4) the last $x-n$ have distinct orders from $h-1$ down to $h-(x-n)$, all at least $n$. Since these orders are below $p$, the falling-factorial Vandermonde gives Wronskian order equal to their total less $\binom{x}{2}$. This is $(x-n)(h-x)$. At $x=h$ this proves the nonzero minor needed to continue. It proves (3) throughout.

## Recovering the central logarithmic derivative

Let $F=\sum_u z_u$. With $\varepsilon=a-2m$ the following identity holds in $\mathbb F_p(T)$.
$$
          4H\frac{\tau_m'}{\tau_m}
              =\varepsilon-F^2+(2\varepsilon-1)H\frac{P'}P .           \tag{5}
$$
Both sides are polynomials of degree at most $p-1$ because $\tau_m$ splits with all roots in the field. At every field point the left side evaluates to $-4\lfloor W^2/4\rfloor$ by the simple root of $H$ with derivative $-1$. The right side is $-W^2$ plus its parity correction, since $H P'/P$ evaluates to $-\zeta$. This proves (5) by interpolation. Also, for $0\le k\le d$,
$$
      \sum_u z_u^{2k+1}
        =\sum_{j=0}^k\binom kj H^j\frac{F^{(j)}}{d(d-1)\cdots(d-j+1)}
$$
with empty product one. This follows by expanding $z_u(1+Hv_u)^k$. For instance $S_1=F$ and $3S_2=F^3-F+2HF'$. The last formula applies when $p>3$. It shows how the first two nonconstant tests retain derivative information even though their values at field points depend only on $W$.

## What the identity cannot give on its own

A high-bias row now fixes the charge at **every width at or above its minority count**. However the upper bound from degree already pays exactly those charges in the earlier signed estimate. The cost from smaller widths depends on the full Euclidean algorithm, not only on the sign counts. Generic distinct indeterminates can make every intermediate degree occur, by the nonvanishing of generic subresultants. For a direct construction one can run the Euclidean algorithm backwards with prescribed nonconstant monic quotients of the required degrees, ending at one. Generic choices make all roots simple and disjoint, since each new polynomial is a generic multiple of the last plus the preceding coprime polynomial. This statement concerns one partition over the algebraic closure. It does not show simultaneous realizability for many shifts of a single prime-field set.

The [verifier](../../../scripts/probes/probe_paley_staircase.py) uses the dual Jacobi–Trudi determinant independently of the alternant proof. It checks 2,108 polynomial identities, all field shifts of those examples, 11,474 instances of (2) and 248 extra low-bias zeros via (3). Neither the all-width identity nor the Euclidean calculation is yet checked in Lean.

~~~sh
python3.12 -B scripts/probes/probe_paley_staircase.py
~~~
