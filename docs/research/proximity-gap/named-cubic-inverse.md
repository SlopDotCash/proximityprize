# A cubic inverse on both named prime fields

At order 128 over either designated prime, two equal-size locators
supported off 1 agree modulo $Y^3-1$ **exactly when their path counts
and phase agree**. This resolves the finite-field collision question in
[the path maximum](cubic-path-maximum.md#a-restriction-over-the-named-fields).
It applies separately to each prime.

Consequently at length $2^{30}$, quarter rate and **763,363,329 errors**,
the maximum number of messages supplied by the fibre construction at one
of its rational centres is **1,257,484,486** in each field. The full
list could include other messages. We bound their shift stabilizers by
$2^{21}$ and prove that equality requires at least 32 fibres with
adjacent pairs on the order-512 quotient. These results use written
proofs and exact computations outside Lean.

## The order-128 theorem

Write $p_1,p_2$ for the two primes, in order
$$
\begin{aligned}
 p_1&=365375409332725729550921208179070755120141565953,\\
 p_2&=730750818665451459101842416358141509841924915201 .
\end{aligned}
$$
Let $\zeta$ have order 128 and $T\subseteq\{1,\ldots,127\}$. Put
$L_T(Y)=\prod_{j\in T}(Y-\zeta^j)$. The parent of $j$ is $-2j$
modulo 128, stopping at 64. Write $v_T(r)$ for the number of
selected nodes on the path from odd $r$ to the root, inclusive.
Expand each selected internal node into its two children until only
leaves remain, retaining repetitions. Let $S_T$ be the sum of the
expanded parents modulo 128 and $V_T=\sum_{r\ {\rm odd}}v_T(r)$.

For $|T|=|U|$, the following three conditions are equivalent.

1. $L_T\equiv L_U\pmod{Y(Y^3-1)}$.
2. $L_T\equiv L_U\pmod{Y^3-1}$.
3. $v_T=v_U$ and $S_T=S_U$.

Recall the [expansion identities](cubic-inverse.md#recovering-the-phase)
$$
\begin{aligned}
 L_T(Y)&\equiv(-Y)^{V_T-|T|}\zeta^{S_T}
       \prod_{r\ {\rm odd}}(Y-\zeta^r)^{v_T(r)}\pmod{Y^3-1},\\
 L_T(0)&=(-1)^{V_T}\zeta^{2S_T+\sum_{r\ {\rm odd}}r v_T(r)} .
\end{aligned}
$$
They give the implication from 3 to 1. Condition 1 implies 2 directly.
Suppose now that 2 holds.

### Symmetric path counts

Put $w_j=1_T(j)-1_U(j)$ and $d_r=v_T(r)-v_U(r)$. Index pairs of
leaves by odd $1\le r<64$. The [single-anchor comparison](mu128-unit-ellipsoid-transfer.md#single-anchor-locator-values-and-roots-of-unity)
uses the matrix
$$
 \Phi_{rj}=\sum_{b=0}^6\sum_{\epsilon=\pm1}
       [j\equiv\epsilon 2^b r\pmod{128}].
$$
Its output is $d_r+d_{-r}$, counting the common root twice.
Equality at 1 implies that the product of $(1-\zeta^r)$ to these
exponents is a 128th root of unity. This follows by expanding at
1 and replacing $1-\zeta^{-r}$ by $-\zeta^{-r}(1-\zeta^r)$.
The single-anchor check, replayed at squared source radius 127,
forces $\Phi w=0$. Thus $d_{-r}=-d_r$ and $V_T=V_U$.

### Signed path counts

Let $\omega$ be a primitive cube root, adjoining it if necessary.
Divide the expansion at $\omega$ by the one at 1 and compare the
two supports. The expansion counts are equal, and pairing opposite
leaves gives
$$
 \prod_{1\le r<64,\ r\ {\rm odd}}
       \left(\frac{\omega-\zeta^r}{1-\omega\zeta^r}\right)^{d_r}=1.       \tag{1}
$$
Indeed $(\omega-x)(1-x^{-1})/((1-x)(\omega-x^{-1}))=
(\omega-x)/(1-\omega x)$. All factors are units since the orders
are coprime and the leaf exponents are odd.

For $1\le j\le127$ put
$$
 D_{rj}=\sum_{b=0}^5
   \big([j\equiv(-2)^b r]-[j\equiv-(-2)^b r]\big)
$$
with congruences modulo 128. The shared root cancels. The first
32 odd columns form an identity matrix. With $d$ restricted to our
32 representatives and $G=DD^{\mathsf T}$ we have
$$
 Dw=2d,\qquad 4d^{\mathsf T}G^{-1}d\le\|w\|^2\le126.                 \tag{2}
$$
The first inequality projects orthogonally to the row space of $D$.
The second uses even symmetric difference on 127 sites. For size 36
we can use 72.

At $p_1$ Frobenius exchanges $\omega$ and $\omega^{-1}$, so the
ratios in (1) are inverted by Frobenius and have norm one. At $p_2$
they are prime-field units. In each case project the group of order
$N$ to order $M$ by raising to $N/M$.

| Prime | $N$ | $M$ | Vectors at 72 | Vectors at 126 |
|---|---:|---:|---:|---:|
| First | $p_1+1$ | 3136165779144153950385700547466 | 1 | 1 |
| Second | $p_2-1$ | 8091680597047176816544972800 | 1 | 95 |

The counts include zero and impose both (2) and the projected
logarithm congruence. Direct evaluation of (1) rejects all 94 nonzero
candidates. Thus $d=0$. Cancellation at 1 now recovers $S_T=S_U$,
completing the proof. One generator suffices, since multiplying
indices by any odd unit permutes paths and scales phases by that unit.

## Application to the rational centres

Normalize the grid to $\mu_n$ with $n=128h=2^{30}$ and $k=32h$.
Fix $a\in\mu_h$ and a size-36 locator $R$ as above. Put
$B(Y)=Y(Y^2+Y+1)$ and $H(X)=(X^h-1)/(X-a)$. Use the received value
$H(x)R(x^h)/((x^h-1)B(x^h))$ away from the pole fibre $x^h=1$
and zero there. Consider messages $P$ of degree below $32h$ with
at least $37h-1=310378495$ agreements and set
$$
 W(X)=R(X^h)-(X-a)B(X^h)P(X).
$$
The [fibre argument](cubic-path-maximum.md#rigidity-for-the-rational-centres-in-characteristic-zero)
identifies all such messages with $W$ invariant under $\mu_h$
with the locators $L_T$ of size 36 in the remainder class of $R$
modulo $(Y-1)B(Y)$. Indeed invariance gives a polynomial in $X^h$,
the roots supply 36 distinct ordinary fibres, and evaluation at $a$
and division by $B$ recover the remainder. Conversely the quotient
message $H(X)((R-L_T)/((Y-1)B))(X^h)$ has the required agreements.

The [exact path count](cubic-path-maximum.md) now applies over each
prime. The largest class has 1,257,484,486 members. Exactly the
constant path vector two with phase $2\bmod4$ attains it. This is
183,742,662 above the first budget and 889,999,162 below the second.
For a repeated centre all rows agree with one another on more than
$k-1$ sites and therefore coincide, so the same conclusion holds
at every positive width.

## An order-256 projection

The following auxiliary result uses only two moments and two
comparisons. Let $z$ have order 256. For nonnegative integer counts
$c_j$ of even total mass put $F(Y)=\prod_{j=0}^{255}(Y-z^j)^{c_j}$
and $a_j=c_j-c_{j+128}$ for $0\le j<128$. Assume
$$
 \sum_j c_j z^{\pm j}=0,\qquad
 F(\omega)=F(-\omega),\qquad F(\omega^2)=F(-\omega^2).
$$
Then
$$
                 \sum_{j=0}^{127}a_j^2\le288\quad\Longrightarrow\quad a=0.       \tag{3}
$$
This permits counts on the pole fibre. Define
$$
 C(x)=\frac{\omega-x}{\omega+x},\qquad
 E(x)=\frac{1+x+x^2}{1-x+x^2}.
$$
Taking ratios at the opposite arguments and using even mass gives
$\prod_j C(z^j)^{a_j}=1$. Multiplying by the corresponding identity
for $\omega^2$ gives $\prod_j E(z^j)^{a_j}=1$.

First put $u_0=a_0$ and $u_j=a_j-a_{128-j}$ for $1\le j<64$.
The function $E$ is invariant under inversion, goes to its reciprocal
under negation and has $E(z^{64})=-1$. Since
$a_{64}\equiv\sum_{j=0}^{63}u_j\pmod2$ by even mass, the sign is
determined. Adding the two moments and using the product for $E$ gives
$$
 \sum_{j=0}^{63}(z^j+z^{-j})u_j=0,\qquad
 \prod_{j=0}^{63}(-E(z^j))^{u_j}=1,\qquad \|u\|^2\le576 .
$$
The squared norm bound follows from $(x-y)^2\le2(x^2+y^2)$.
The combined congruence lattice contains only zero in this ball.

Thus $a_0=0$, $a_j=a_{128-j}$ and $a_{64}$ is even. Set
$v=(a_1,\ldots,a_{63},a_{64}/2)$. Using $z^{128-j}=-z^{-j}$
and $C(-x)=C(x)^{-1}$ gives
$$
 \sum_{j=1}^{64}(z^j-z^{-j})v_j=0,\qquad
 \prod_{j=1}^{64}\left(\frac{C(z^j)}{C(z^{-j})}\right)^{v_j}=1,
 \qquad \|v\|^2\le144 .
$$
Here the ratio at $j=64$ equals $C(z^{64})^2$. The ratios have
norm one in the nonsplit case since replacing $\omega$ by its
inverse interchanges $C(x)$ with $C(x^{-1})$ up to a minus sign.
The second lattice check forces $v=0$, proving (3).

## How much shift symmetry can remain?

The polynomial $W$ is monic of degree $36h$. It has at least $36h-1$
distinct roots off the pole fibre and all its roots lie on the grid,
since their product is $R(0)\in\mu_{128}$. The subtracted term in
$W$ is divisible by $X^h$ and has degree at most $35h$. Hence the
first $h-1$ coefficients next to both ends vanish. Newton's identities
for $W$ and its reciprocal imply
$$
           \sum_{W(\alpha)=0}\alpha^j=0\qquad(0<|j|<h)
$$
with multiplicity. For example, projecting the roots by $X^{h/2}$
gives the two moments in (3). For $\beta^{h/2}=\pm\omega$ the
value $W(\beta)=R(\omega^2)$ is fixed. Multiplying over each set
of preimages proves the first cubic comparison for the projected
locator, since $\prod_{\beta^m=y}W(\beta)$ is its value at $y$
up to a sign independent of $y$. The other comparison is identical.

Let $s$ be the order of the stabilizer of $W$ under $X\mapsto\lambda X$
for $\lambda\in\mu_h$. Suppose $1<s<h$. An entire orbit of repeated
roots or pole roots would waste at least two degrees, so all roots
are simple and ordinary. Write $W(X)=L(X^s)$ and $q=h/s$.
The $36q$ roots of $L$ lie in $\mu_{128q}$. Their moments vanish
for $0<|j|<q$ by dividing the moments at $sj$ by $s$.
Project these roots by the power $q/2$ to $\mu_{256}$. The preceding
product argument works directly for $L$, since $L(y)=R(y^q)$
whenever $y^q$ is a primitive cube root. Thus the projected counts
satisfy both comparisons and moments. Their energy is at most
$(q/2)\sum c_j=18q^2$ since $c_j\le q/2$.

For $q=2$, (3) makes the support of $L$ antipodally paired, forcing
invariance under all of $\mu_h$. This contradicts $s<h$. Hence
every message outside the fibre construction has **$s\le h/4$**.
For $m_y$ the number of distinct ordinary roots over $y$, the
[shift intersection bound](cubic-path-maximum.md#a-restriction-over-the-named-fields)
therefore improves to
$$
             \sum_y m_y(h-m_y)\ge (3h/4)(4h-1).
$$

At $q=4$, (3) again applies. The four sites over each element of
$\mu_{128}$ must have equal occupancies in the two opposite pairs.
Thus each fibre is empty, full or contains two adjacent sites. Write
$J$ for the indices of the last type and $\xi$ for a primitive
512th root. Each adjacent pair starts at $\xi^{j+128b_j}$ for some
$b_j\in\{0,1,2,3\}$. Full fibres alone would give a larger stabilizer.
The total size 144 makes $|J|$ even and at most 72.

For $r=\pm1,\pm3$, full fibres contribute zero to the moments, while
each adjacent pair contributes a factor $1+\xi^{128r}\ne0$ times
the $r$th power of its start. Consequently
$A(X)=\sum_{j\in J}X^{j+128b_j}$ vanishes at the four distinct
$\xi^r$. Modulo $X^{256}+1$ the terms occupy distinct positions up
to sign, so multiplication by $A$ has rows of squared length $|J|$.
Its determinant is nonzero by irreducibility over the rationals and
is divisible by $p^4$ by the four independent evaluations modulo
$p$. Hadamard gives $30^{128}<p^4\le |J|^{128}$. Therefore
**$32\le |J|\le72$**.

### A limitation of the projected tests

Take $A_0=\{2,6,10,38,42,46\}$ and $B_0=\{14,18,22,26,30,34\}$.
Let $C_0$ consist of the smallest 18 positive indices below 128
outside these sets and their children in the negative-doubling tree.
The supports
$$
 U=C_0\cup A_0\cup\operatorname{ch}(B_0),\qquad
 V=C_0\cup B_0\cup\operatorname{ch}(A_0)
$$
of size 36 have the same paths and phase by expansion and equality
of the parent sums. Take all four lifts of $C_0$ and the lifts
$j,j+128$ for $j\in U\triangle V$. This gives 36 adjacent pairs.
The nontrivial shifts lose 36, 72 and 36 sites. The order-256
projection is balanced and the order-128 projection has locator
$L_U^2 L_V^2$ with the same joint remainder as $L_U^4$. The sum of
the 144 exponents is $400\bmod512$, matching $4\sum_{j\in U}j$.
Nevertheless the first moment is nonzero on each prime. The example
passes the projected conditions and size bounds but cannot arise
from such a $W$. The existence of non-fibre messages remains open.

## Reproduction

Use Python 3.10 or newer with python-flint, fpylll, cysignals and a
C++17 compiler. The first command verifies the inverse, the order-256
projection and the example. The second independently recomputes the
maximum over path classes and the budget margins.

~~~sh
python3 -B scripts/probes/fourth_order_lists/named_cubic_inverse.py
python3 -B scripts/probes/fourth_order_lists/cubic_path_maximum.py
~~~

The [inverse verifier](../../../scripts/probes/fourth_order_lists/named_cubic_inverse.py)
uses the existing order-128 and order-256 field certificates and
[320 additional logarithms](../../../scripts/probes/fourth_order_lists/named_cubic_inverse.json).
Each row is checked by exponentiation. For a group of order $N$ and
retained order $M$ the log $\ell$ for $x$ means
$g^{\ell N/M}=x^{N/M}$. The code verifies $g^N=1$ and
$g^{N/l}\ne1$ for every prime $l\mid M$. Thus $g^{N/M}$ has order
$M$ and an exact multiplicative relation implies the corresponding
congruence. The first norm-one generator is $(11+\omega)^{p_1-1}$.
At the second prime the scalar generator is 37 and $\omega$ is its
$(p_2-1)/3$ power.

For $u$ use prime-field logarithms of $E(z^j)$ at orders $p_1-1$
and $M_2$ respectively, where $M_2$ is the second modulus in the
path table. Add half the modulus to each logarithm to retain the
fixed sign. Both projection exponents are odd. For $v$ use the path
groups with retained orders $M_1/314389970096827$ and
$M_2/202172094073993$. In each lattice the verifier imposes the
additive and multiplicative congruences successively, checking basis
membership and index. It checks that each reduction preserves the
Gram matrix by an integral unimodular change of basis.

For (2) enumerate the signed vectors in both basis orders. In the
scaled integral Gram form write $\Delta_i$ for the leading principal
minor of order $i$, with $\Delta_0=1$. With coordinates numbered
from zero, the contribution at $i$ is
$$
 \frac{(\Delta_{i+1}x_i+
        \sum_{j>i}\Delta_{i+1}\mu_{ji}x_j)^2}
      {\Delta_i\Delta_{i+1}}
$$
where $\mu$ denotes the Gram–Schmidt coefficients. The code checks
integrality of the numerator coefficients, maintains remaining
budget times $\Delta_{i+1}$ and takes exact integer square roots
with both endpoints included. For (3) use the
[integer outer enumeration](mu256-joint-transfer.md#excluding-nonzero-projected-exponents)
with block size 24. Floating point can affect the quality of the
basis reduction, while the checked integral transform and rational
enclosures determine validity. Both closed balls contain only zero
on each prime.

| Prime | Nodes for $u$ | Nodes for $v$ |
|---|---:|---:|
| First | 3,926 | 4,484,143 |
| Second | 1,119,348,794 | 17,283,966 |

The node counts record one replay and can vary with the reduced basis.
The certificate requires exclusion throughout the closed balls.
