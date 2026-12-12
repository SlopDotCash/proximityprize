# Why a polynomial almost constant on 136 fibers must fold

There is a point where counting the defects of a polynomial gives
more information than counting its agreements. Here the defects
would have to fit into one of two shapes. A cubic rational function
could organize them within each fiber. Alternatively, a rational
function of degree four on the quotient could select one exceptional
subfiber in each of 129 fibers.

Both descriptions lead to contradictions involving multiplicity.
For the cubic, an unusually large number of rotation coincidences
forces an expansion at zero to agree with a short rational function
to high order. For the quartic, one can construct a nonzero function
that would vanish six times at every match. Both steps use the
fact that the logarithmic derivative of a large power has small
degree. The rotations in the first step and the auxiliary
polynomial in the second make that fact useful in different ways.

## A theorem about the message alone

Let $K$ be the BLS scalar field, $m=2^{22}$, $n=256m$, $k=128m$,
$Y=X^m$, $J=7m/128=229376$. Use the grid $\mu_n$.

**Theorem.** Let $Z$ be any polynomial of degree at most $128m$.
Suppose that on some set $I$ of 136 fibers there are more than
$$
                    132m-J=553418752
$$
sites where $Z(x)=W_{x^m}$, for arbitrary constants $W_y$.
Then $Z\in K[X^m]$. The constants, and even the choice of
fibers, can depend on $Z$. There is no received-word hypothesis.

This improves the 136-fiber case of the
[power graph estimate](mca-diagonal.md). The proof uses just
the indicated roots of unity and characteristic greater than 316.
It works in characteristic zero as well.

**Consequence for the [two-pole family](mca-all-pencils.md).**
Keep the ordinary presentation, with arbitrary pole and puncture
values. At $132m+2452$ hits allow all the previously eligible
witnesses, and also arbitrary witnesses with fewer than
**231,828 hits outside some 136 nonpole fibers**. This suffices
because the cleared value $Z=(X-a)f$ at an ordinary hit is
$A_t(y)/D(y)$, and at $a$ the cleared equality holds regardless.
The theorem forces every additional witness into quotient form.
In fact it suffices to find more than $132m-J$ constant-template
matches for $Z$ on any 136 fibers, independently of where the
actual hits are. The first failure for this enlarged class is
still **520,091,245 errors**.

For arbitrary received pairs the theorem still applies to
$(X-a)(f-g_0-tg_1)$ for any two codewords $g_0,g_1$. It does
not show that such a concentration exists, or bound all quotient
witnesses for arbitrary received values.

## Recovering the locator

Suppose for contradiction that $Z\notin K[X^m]$. Let
$\pi(Y)=\prod_{y\in I}(Y-y)$, let $L$ be the monic locator of
the $e$ discrepancies with $W_y$ on these fibers, and put $Q=LZ$.
Then $e<4m+J$. Expand in the $m$ residue classes
$$
        L=\sum_{i<m}X^i L_i(Y),\qquad Q=\sum_{i<m}X^i Q_i(Y).
$$
Their coefficient degrees in $Y$ are at most 4 and 132 respectively.
For each fiber $y\in I$, $Q-W_yL$ vanishes on all $m$ sites, hence
$Q_i(y)=W_yL_i(y)$ for every $i$. Thus every two-column minor of
$(L_i,Q_i)^\top$ is a scalar multiple of $\pi$. Some minor is
nonzero. Otherwise $Z=Q/L\in K(Y)$, and a polynomial in $X$
belonging to $K(X^m)$ lies in $K[X^m]$ by decomposition in residues.

In particular $e\ge4m$. Put $j=e-4m$. All columns of index above
$j$ vanish, since their determinants with every other column
have degree at most 135. Two independent columns span all the
others **over the constant field** by Cramer's rule. Thus
$$
 L=A(Y)P(X)+C(Y)S(X),\qquad Q=B(Y)P(X)+D(Y)S(X),\qquad
 AD-CB=\lambda\pi,\quad \lambda\ne0.                         \tag{1}
$$
Here $\deg A,\deg C\le4$, $\deg B,\deg D\le132$,
$\deg P,\deg S\le j$. The pair $A,C$ is coprime. A common root
would belong to $I$ by (1), and then $B,D$ would vanish there
too by interpolation, giving a double root of $\pi$. Also $P,S$
are coprime. A common root $x$ would be a simple discrepancy
root of $L$. At $y=x^m$ both $B-W_yA$ and $D-W_yC$ vanish, so
$Q-W_yL$ would have a double root at $x$. This contradicts
$Q-W_yL=L(Z-W_y)$ and the definition of a discrepancy.
The maximum degrees of $A,C$ and of $P,S$ must be exactly 4
and $j$ by $\deg L=4m+j$.

### Descending the rotations

Let $\mu_h$ be the stabilizer of $P/S$ under the rotations in
$\mu_m$. The polynomials $P,S$ are linearly independent by the
choice of the two columns. Coprimality implies they transform
by the same constant under each stabilizing rotation. One is
nonzero at zero, so that constant is one. They are polynomials
in $U=X^h$. Put $M=m/h$ and $b=j/h$. Now $Y=U^M$ and the
rational function $P/S$ in $U$ has degree $b>0$ and trivial
rotation stabilizer in $\mu_M$. Continue to write $L,Q,P,S$
for the descended polynomials. The locator has $4M+b$ distinct
roots, in the group of order $256M$. Write $q_y$ for their
counts over $y\in I$.

On each fiber the locator is one projective level of $P/S$, so
$q_y\le b$. For any $\xi\in\mu_M$ other than one,
$$
              P(\xi U)S(U)-P(U)S(\xi U)
$$
is nonzero and has at most $2b-2$ nonzero roots, since the
constant and degree-$2b$ coefficients vanish. Counting ordered
pairs of distinct errors in one fiber gives
$$
 \sum_y q_y(q_y-1)\le 2(b-1)(M-1),\qquad
 (4M+b)^2\le136\big(2(b-1)(M-1)+4M+b\big).                    \tag{2}
$$
With $M\mid2^{22}$ and $0<b<7M/128$ the only possibilities are
$(32,1)$ and $(64,3)$. The verifier checks the dyadic possibilities
in decreasing $b$, stopping as soon as the second inequality
fails, since the right side minus the left increases in this range.

### Why the cubic cannot occur

Suppose $M=64$ and $b=3$. There are 259 discrepancies. Let
$z,t_3$ count empty and triply occupied fibers. There are
$13-2z+t_3$ singleton fibers, and the ordered pairs in (2)
number $246+2z+2t_3\le252$. Hence at most 16 singleton fibers.

Define the divided difference and the full rotation product
$$
 H(U,V)=\frac{P(U)S(V)-P(V)S(U)}{U-V},\quad
 T(U)=\prod_{\xi\in\mu_{64}}H(U,\xi U),\quad h_0(U)=H(U,0).
$$
The bidegree of $H$ is at most $(2,2)$. All factors are nonzero.
The identity factor is nonzero by separability, since the rational
degree is three in characteristic greater than three. Thus
$\deg T\le256$. Each root of $L$ in a multiply occupied fiber
is a root of $T$. Reducing $T/L=N/E$ to lowest terms gives
$$
                         \deg E\le16,\qquad\deg N\le13 .
$$
On the other hand $\prod_\xi H(U,\xi V)$ is invariant under
rotations of $V$ and has constant term $h_0(U)^{64}$ in $V$.
Set $V=U$ to obtain $T\equiv h_0^{64}\pmod{U^{64}}$. Also
$L\equiv L_0=A(0)P+C(0)S\pmod{U^{64}}$. Consequently
$$
                        E h_0^{64}\equiv N L_0\pmod{U^{64}}.    \tag{3}
$$
Both $E$ and $K_0=NL_0$ are nonzero of degree at most 16,
using $L_0(0)=L(0)\ne0$. In particular $h_0\ne0$. If $h_0$
were constant the span of $P,S$ would contain $U$ by the formula
for $H(U,0)$. Computing $H$ in this new basis just scales it
and gives total degree at most three. This would give
$\deg T\le192$ although $T$ shares at least 243 roots with $L$.

Finally differentiate (3). Multiplying through gives
$$
       h_0 E K_0'-(64 h_0' E+h_0 E')K_0\equiv0\pmod{U^{63}}.
$$
The degree is at most 33, so this identity holds everywhere.
Thus $h_0^{64}E$ and $K_0$ have identical logarithmic derivatives.
Comparing the leading terms forces equal degrees in the field,
impossible since their integer degrees are in $[64,144]$ and
$[0,16]$ respectively. This excludes the cubic.

## Why a quartic cannot select the exceptional positions

For $M=32,b=1$ each error is alone in its descended fiber.
Thus 129 fibers contain errors and seven are complete.
Absorb the linear change of coordinates $P,S$ into (1) and write
$$
                     L=U B_0(Y)-A_0(Y).
$$
Both $A_0,B_0$ are nonzero and coprime of degrees at most four.
Every error gives $U=A_0(y)/B_0(y)$ with $U^{32}=y$. This
would supply 129 distinct solutions of
$$
       A_0(y)^{32}=y B_0(y)^{32},\qquad y^{256}=1 .              \tag{4}
$$
We prove there are at most 117.

### Constructing a function that vanishes six times

Set $F=Y^{256}$ and $G=A_0^{32}/(Y B_0^{32})$. At every match
$F=G=1$. Let $D_0$ be the monic polynomial over the algebraic
closure with simple roots exactly at the distinct nonzero roots
of $A_0 B_0$. Put $d=\deg D_0\le8$. If $d=0$ then $G$ is a
nonzero constant times $Y^{32j-1}$ for an integer $j$. The
exponent is odd and therefore invertible modulo 256, allowing
at most one match.

Otherwise set $N=\lfloor15d/2\rfloor+1$. Seek a rational function
$$
           \Phi=\sum_{i=0}^1\sum_{j=0}^3 C_{ij}(Y)F^iG^j,\qquad
                         \deg C_{ij}<N .
$$
Use the Euler derivative $\theta=Y\,d/dY$. The logarithmic
derivative $\theta F/F$ is 256, while
$$
      \theta G/G = 32Y(A_0'/A_0-B_0'/B_0)-1
$$
has denominator dividing $D_0$ and is bounded at infinity.
In particular $D_0\theta G/G$ has degree at most $d$.
We have
$$
 D_0^r\theta^r\Phi=\sum_{i,j} C_{ij,r}F^i G^j,\qquad
                   \deg C_{ij,r}<N+rd .
$$
Indeed, starting at $C_{ij,0}=C_{ij}$, replace each coefficient
$C$ at step $r$ by
$$
 D_0\theta C + (256iD_0+jD_0\theta G/G-r\theta D_0)C .
$$
Require $\sum_{i,j}C_{ij,r}=0$ identically for $0\le r<6$.
These are at most $6N+15d<8N$ homogeneous linear conditions.
Choose a nonzero tuple of coefficients.

### Nonvanishing is essential

Suppose this tuple gives $\Phi=0$ identically. Collect the
coefficients of $G^j$ into $H_j=P_j+Y^{256}Q_j$, with
$\deg P_j,\deg Q_j<N$. At least one $H_j$ is nonzero since
$N\le61$. One of $A_0,B_0$ has at least $d/2$ distinct nonzero
roots. In the first case take the lowest index with $H_j\ne0$,
in the second the highest. At every one of those roots
$H=H_j$ must vanish to order at least 32. Indeed dividing by
the corresponding power of $G$, all other terms have that much
vanishing by coprimality.

Write $H=P_0+Y^{256}Q_0$ here, using subscripts for the two
short polynomials, independently of the chosen index. Then
$$
 \begin{aligned}
 V &=Y(P_0'Q_0-P_0Q_0')-256 P_0Q_0\\
   &=Y(H'Q_0-HQ_0')-256 H Q_0.
 \end{aligned}
$$
This vanishes to order at least 31 at each of the selected roots,
yet $\deg V\le2(N-1)\le15d<31d/2$. Thus $V=0$. If both short
polynomials are nonzero its top coefficient would be the product
of their leading coefficients times
$\deg P_0-\deg Q_0-256$, a nonzero scalar in the stated
characteristic. If just one is nonzero its degree is too small
for the required vanishing of $H$ at the nonzero roots. This
proves that $\Phi\ne0$.

### Counting the matches

Each match avoids the zeros and poles of $F,G,D_0$, and the
six identities give $\theta^r\Phi(y)=0$ for $0\le r<6$.
Since $y\ne0$ these imply vanishing of the ordinary derivatives
through order five by a triangular change with diagonal $y^r$.
The characteristic permits division by the corresponding
factorials. Clearing the denominator gives a nonzero polynomial
$Y^3 B_0^{96}\Phi$ vanishing to order at least six at each
match. Its degree is at most
$$
              (N-1)+256+3\cdot129\le703.
$$
There are at most $\lfloor703/6\rfloor=117$ matches. This excludes
the final shape and proves the theorem.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaNearFibers.lean)
checks the logarithmic derivative obstruction to a short
approximation in (3) and the impossibility of the shifted
derivative identity for two nonzero short polynomials.
The structural reduction, rotation product and auxiliary function
argument are written proofs. The [arithmetic verifier](../../../scripts/probes/probe_mca_near_fibers.py)
checks the discrete alternatives, the cubic inequalities and
the multiplicity parameters for all possible radical degrees.

```sh
python3 scripts/probes/probe_mca_near_fibers.py
```

At exactly $132m-J$ template matches the rotation bound begins
to allow $M=128,b=7$. This argument gives no construction or
exclusion of that case.
