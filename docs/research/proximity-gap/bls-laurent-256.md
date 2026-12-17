# Exact BLS cutoff for order-256 Laurent locators

At rate $1/8$ on the BLS12-381 scalar field, the first error count
at which the construction below can exceed the GRAND list budget is
**931,135,489**. The upper bound on population allows arbitrary received
symbols, even within one fibre. It uses the actual field and requires
no agreement pattern shared across primes as in the
[common Laurent bound](common-laurent-lists.md).

This is a written proof with an [exact verifier](../../../scripts/probes/bls_laurent_256.py)
and [projected logarithms](../../../scripts/probes/bls_laurent_256.json).
The unrestricted GRAND first failure remains open. In particular the
exclusion here does not cover other quotient orders or unrestricted
unions of parameter choices.

## Families and threshold

Use the prime and budget
$$
\begin{aligned}
 p&=52435875175126190479447740508185965837690552500527637822603658699938581184513,\\
 B&=\lfloor p/2^{128}\rfloor=154095187621958656428822154526901524485.
\end{aligned}
$$
Write $n=2^{30}$, $h=2^{22}$, $k=32h$, $G=\mu_{256}$. Normalize
the domain to $\mu_n$ by scaling. Each $y\in G$ has $h$ preimages
under $x\mapsto x^h$. Work over $\mathbb F_p$ or an extension, including
packing interleaved coordinates into the coefficients of an indeterminate
when the resulting scalar messages have the stipulated representation.

For **each** $m=0,\ldots,256$ fix one polynomial $P(Y)$, one integer
$a\ge0$, one **nonzero** polynomial $H(X)$, one polynomial $F(X)$
of degree below $k$ and one nonzero scalar $c_0$. These data may vary
with $m$ but are fixed within that size. Include all messages
$$
\begin{aligned}
 f(X)&=F(X)+H(X)Q(X^h),\qquad \deg f<k,\\
 Y^a Q(Y)&=P(Y)-cL_T(Y),\qquad Q\text{ polynomial},\\
 L_T(Y)&=\prod_{u\in T}(Y-u),\qquad T\subseteq G,\quad |T|=m,\quad c\in c_0G .
\end{aligned}
$$
In particular a fixed leading or fixed constant coefficient of the
scaled locator enforces the coset condition, since $L_T(0)\in G$.
We allow multiple $c$ for the same $T$ subject to these conditions.

For any received word, at most
$$
                 52572157437349170201508822962495789718<B/2          \tag{1}
$$
distinct messages in this union have at least $34h=142606336$ hits.
At $34h-1$ hits a single family can exceed $B$.

### Attainment

Reserve the label $1$. Among the 33-subsets of the other labels a
single product class contains at least
$$
 \left\lceil\binom{255}{33}/256\right\rceil
 =1345286033375195479436072851227590347643>2^{128}
$$
sets. Take one such set $R$ as reference, and choose $P=L_R$,
$a=1$, $F=0$, $c_0=c=1$. Then $Q=(L_R-L_T)/Y$ is polynomial
of degree at most 31 by the common constant term and monicity.
Choose $H$ as the product of the $h-1$ linear factors for all but
one site of the reserved fibre. The messages are distinct and have
degree at most $32h-1$. Against $w(x)=H(x)L_R(x^h)/x^h$, each
hits the selected fibres and those $h-1$ sites. This gives
$n-34h+1=931135489$ errors.

## Two ways to force a restriction

Write $\lambda=\deg H$. If $\lambda\ge k$, only $Q=0$ is possible,
so this size contributes at most one message. Otherwise set
$$
                         r=\left\lceil(k-\lambda)/h\right\rceil
                         \in\{1,\ldots,32\}.
$$
Then $\deg Q<r$. The coefficients of $cL_T$ outside $[a,a+r-1]$
are fixed. If $a>m$ this fixes the whole locator, hence at most one
message. For $0\le a\le m$ we distinguish two cases.

* If $m\ge r+2$, then for $a=0,1$ the top two coefficients are fixed
  since $a+r-1\le m-2$. For $a\ge2$ the bottom two are fixed.
  The first pair fixes $c$ and $\sum_{u\in T}u$. The second fixes
  $\sum_{u\in T}u^{-1}$ by the ratio of the linear to the nonzero
  constant coefficient, and determines $c$ once $T$ is known.
  Inverting all roots reduces the second count to the first.
* Otherwise $m\le r+1\le33$ and $mh+\lambda<34h$. Indeed
  $(r-1)h<k-\lambda$, so $(r+1)h+\lambda<k+2h$.
  The selected fibres and the zeros of $H$ cover at most
  $mh+\lambda$ sites. A qualifying message therefore hits some $x$
  with $H(x)\ne0$ and $y=x^h\notin T$. At that site
  $$
             cL_T(y)=P(y)-y^a\frac{w(x)-F(x)}{H(x)} .                 \tag{2}
  $$
  The right hand side is fixed and must be nonzero. Thus $L_T(y)$
  lies in a prescribed coset of $G$, and (2) determines $c$ for
  each such $T$.

We first bound the coefficient case, then certify the extra-site case
in the BLS field.

## Coefficient restrictions

For $q$ a power of two, put $D=q/2$. A nonzero integral polynomial
$V$ of degree below $D$ has nonzero integral norm in the ring
$\mathbb Z[Z]/(Z^D+1)$, since $Z^D+1$ is cyclotomic. At the $D$
primitive complex $q$th roots its squared values average to
$\|V\|_2^2$, the sum of squared coefficients, by orthogonality.
Hence the absolute norm is at most $(\|V\|_2^2)^{D/2}$. If $V$
vanishes at $s$ distinct primitive $q$th roots modulo $p$, its norm
is divisible by $p^s$. Indeed the multiplication matrix modulo $p$
has nullity at least $s$ in evaluation coordinates, and the norm is
its integral determinant, so the claim follows by Smith normal form.

### One sum for sizes through 39

Take a primitive 256th root $z$. In each pair $\{z^j,-z^j\}$,
$0\le j<128$, record $+1$ or $-1$ for a singleton according to
orientation, and zero for a full or empty pair. Split these coordinates
by parity of $j$. For fixed total sum, either half determines the
other. A difference in just one half gives, after removing a possible
factor $z$, a polynomial of degree below 64 vanishing at $z^2$.
Its squared coefficient norm is at most $4m\le156$ by the squared
triangle inequality. Since $156^{32}<p$, the norm test forces equality.

For $w$ singleton pairs, $i$ in the even half, count the signed
vectors by the smaller half count, then choose the full pairs. Thus
for $m\le39$ the number of sets at fixed sum is at most
$$
 C_m=\sum_{\substack{0\le w\le m\\ w\equiv m\bmod 2}}
 \binom{128-w}{(m-w)/2}
 \sum_{i=0}^w\min\left(2^i\binom{64}i,2^{w-i}\binom{64}{w-i}\right).
$$
For instance $C_{34}=38485604673039884875767150$. This test works
at any sponsor prime admitting the grid.

### Consecutive moments for sizes 40 through 256

For any two feasible supports the power sums agree for every integer
$$
                         1-a\le j\le m-32-a .
$$
For $j>0$, coefficients from degree $m$ down to $m-j$ are fixed,
so divide by the leading coefficient and use Newton's identities.
For $j<0$ use the coefficients from degree zero through $-j<a$,
normalizing the reciprocal polynomial by the constant coefficient.
The zero moment is cardinality. This argument uses only $r\le32$
and includes intervals wholly on one side of zero.

Write $d_i$ for the difference of support indicators at $z^i$.
The interval supplies at least four distinct odd residues modulo
256 and two distinct residues congruent to 2 modulo 4.
The polynomial of coefficients $d_i-d_{i+128}$ for $0\le i<128$
vanishes at the four primitive roots given by the odd tests. Its
squared norm is at most 512 and $512^{64}<p^4$, so $d_{i+128}=d_i$.
For the two even tests divide the evaluations by two and use
$z^2$ with the odd indices $j/2$ distinct modulo 128. Folding again
gives coefficients $d_i-d_{i+64}$ for $i<64$, with squared norm at
most 256. Now $256^{32}<p^2$ forces $d_{i+64}=d_i$.

Thus differences are constant on each of the 64 four-element
blocks. Relative to a fixed support all partially occupied blocks
are unchanged, and solid blocks can trade with empty ones only in
equal numbers. The count is at most $\binom{64}{32}$ for each size.

## An arbitrary extra site on BLS

Fix $y\in G$ and any nonzero $b$. We claim at most
$$
                    C=1440048147220151788279383836                    \tag{3}
$$
subsets $T\subseteq G\setminus\{y\}$ of size at most 33 satisfy
$L_T(y)\in bG$. Replace each root by its quotient by $y$.
The removed factor $y^{|T|}$ lies in $G$, so take $y=1$.
Even when $b$ belongs to an extension, two qualifying products
have ratio in $G$ and both products belong to the base field.

### From products to a congruence

Set $z=7^{(p-1)/256}$, $u_r=1-z^r$ for odd $1\le r<128$.
Index the 255 allowed sites by $z^j$, $1\le j<256$, and form
$$
 A_{rj}=\#\{(\epsilon,v):\epsilon=\pm1,\quad 0\le v<8,\quad
                            \epsilon 2^v r\equiv j\pmod {256}\}.
$$
If $j=2^v t$ with $t$ odd, factoring $1-z^j$ gives the product of
$1-z^l$ for $l=t+i(256/2^v)$, $0\le i<2^v$. For $l>128$ replace
the factor by $-z^l(1-z^{256-l})$. Thus the column of $A$ records
the unit exponents up to a factor in $G$, with both signs counted
when $j=128$.

Use the divisor
$$
 M=\frac{p-1}{6344777249827}
 =2^{32}\cdot3\cdot11\cdot19\cdot10177\cdot125527\cdot859267
       \cdot906349^2\cdot52437899\cdot254760293^2 .
$$
The verifier checks the factorization, primality of its listed
factors by trial division, $z^{128}=-1$, and that
$7^{(p-1)/M}$ has order $M$ by testing each prime divisor.
The 64 supplied integers $\ell_r$ are authenticated by
$$
                   7^{\ell_r(p-1)/M}=u_r^{(p-1)/M}\pmod p .
$$
It also checks all 255 projected factor identities with their
explicit phases. For a difference $w$ of two qualifying indicators,
raising the quotient to power $256(p-1)/M$ kills the phase and the
coset ratio. Consequently
$$
                         \ell^\mathsf{T}Aw=0\pmod{M/256}.             \tag{4}
$$
No logarithm in the leftover factor of $p-1$ is needed.

### Keeping three branches

Pair exponents $j,-j$ modulo 256, setting aside the single site 128.
At valuation $v=0,\ldots,6$ a pair corresponds to a node labelled
by an odd residue up to sign modulo $256/2^v$. Its descendants
are the successive lifts up to sign to larger moduli. Each node
has two children until the primitive leaves, and its two site
columns are both the indicator of its descendant leaves. This
follows directly from $A$. The seven positions divisible by 32
comprise the single site and the top two levels. Removing them
leaves four trees rooted at residues $\pm1,\pm3,\pm5,\pm7$ modulo
16. Each has five levels, 16 leaves and 62 sites.

At least one tree holds at most eight of the selected sites. Choose
such a tree and fix its selection and that on the top seven sites.
For two qualifying sets with these choices, the remaining indicator
difference $w_*$ on 186 sites has squared norm at most 66. Let $A_*$
be the submatrix on those sites and their 48 leaves. All deleted
rows vanish on the retained sites. The difference $e=A_*w_*$
therefore satisfies
$$
 \ell_*^\mathsf{T}e=0\pmod{M/256},\qquad
 e^\mathsf{T}(A_*A_*^\mathsf{T})^{-1}e\le66 .                       \tag{5}
$$
The primitive columns give full row rank. The inequality is the
squared norm of the orthogonal projection of $w_*$ onto the row
space. The following certificate shows that (5) forces $e=0$.

### Exact enumeration certificate

The verifier uses the [joint transfer helpers](../../../scripts/probes/probe_mu256_joint_transfer.py)
and their [integer kernel routine](../../../scripts/probes/probe_mu128_unit_ellipsoid.py).
For $m_0=M/256$ the congruence kernel has index
$m_0/\gcd(m_0,\ell_{*,1},\ldots,\ell_{*,48})$ by the size of the
image in $\mathbb Z/m_0$. Integer Bézout operations isolate the
gcd of the entries and the first basis vector is scaled by that
index. The routine checks the congruences and absolute determinant
of the resulting row basis $K$. Thus no cosets of the kernel are lost.

Form the rational Gram matrix $K(A_*A_*^\mathsf{T})^{-1}K^\mathsf{T}$,
clear its positive denominator $s$, and apply LLL to the integral
Gram matrix. The code verifies the unimodular transformation and
the exact Gram identity. Write $R$ for the reduced integral matrix.
The search must exclude nonzero integer $x$ with $x^\mathsf{T}Rx\le66s$.
In particular
$|x_i|\le\lfloor\sqrt{66s(R^{-1})_{ii}}\rfloor$ by Cauchy–Schwarz.

Exact rational elimination writes
$$
 x^\mathsf{T}Rx=\sum_i D_i\left(x_i+\sum_{j>i}\mu_{ji}x_j\right)^2 .
$$
Set $U=8192$, $w_i=\lfloor1024D_i/s\rfloor>0$, and use integers
$m_{ji}$ with $|U\mu_{ji}-m_{ji}|<1$, checking these inequalities.
With the later coordinates fixed, let
$c_i=\sum_{j>i}m_{ji}x_j$ and $E_i=\sum_{j>i}|x_j|$.
The contribution after scaling by $1024U^2/s$ is at least
$$
                w_i\max(0,|Ux_i+c_i|-E_i)^2 .
$$
Starting with budget $66\cdot1024U^2$, recurse in descending index
order. For remaining budget $b'$ enumerate the capped integers with
$|Ux_i+c_i|\le E_i+\lfloor\sqrt{\lfloor b'/w_i\rfloor}\rfloor$
and subtract the lower bound. Sign symmetry allows the first
nonzero coordinate visited to be positive. Every exact solution up
to sign survives these bounds. At every completed vector the code
checks that the sum of absolute coordinates is zero.

| Omitted residue up to sign | Dimension | Recursive visits | Nonzero survivors |
|---:|---:|---:|---:|
| 1 | 48 | 5,426 | 0 |
| 3 | 48 | 6,126 | 0 |
| 5 | 48 | 20,983 | 0 |
| 7 | 48 | 8,896 | 0 |

Visit counts can depend on the reduced basis. The conclusion is
equality of the integer leaf vectors on the three retained trees
for fixed omitted and top selections.

### Counting a prescribed leaf vector

Give each selected site weight $t=3/10$. In a tree of $d$ levels
each node contributes its occupancy $j\in\{0,1,2\}$ to every leaf
beneath it. The weighted count for a constant leaf vector $u$ is
$$
 F_0(u)=\mathbf1_{u=0},\qquad
 F_d(u)=\sum_{j=0}^2\binom2j t^j F_{d-1}(u-j)^2 .
$$
For an arbitrary prescribed leaf vector $(u_i)_{i=1}^l$ the weighted
count is at most $\prod_i F_d(u_i)^{1/l}$. For one level this is
equality. Otherwise condition on the root occupancy $j$ and apply
the induction hypothesis in each child with $l/2$ leaves. The
result is bounded by
$$
             \sum_{j=0}^2\prod_{i=1}^l
              \left(\binom2j t^j F_{d-1}(u_i-j)^2\right)^{1/l}.
$$
Hölder gives the claimed product, bounded by $\max_u F_d(u)$.

Every set counted in (3) has weight at least $t^{33}$. Sum over
the four choices of omitted tree, its at most eight chosen sites,
and all top selections. For each such choice the other three leaf
vectors are prescribed whenever a qualifying set exists. The
unweighted count is therefore at most
$$
 \left\lfloor 4t^{-33}(1+t)^7
       \left(\sum_{j=0}^8\binom{62}j t^j\right)
       \left(\max_{0\le u\le10} F_5(u)\right)^3\right\rfloor=C .
$$
The verifier computes the recurrence with denominator
$10^{2(2^d-1)}$ at level $d$, so the final floor uses integer
division by $10^{222}3^{33}$.

## Combining the sizes

For (2) take the union over all $n$ sites, giving at most
$$
                     nC=1546239924243986310703967421662756864
$$
messages for the size under consideration. The verifier checks
$\max_{0\le m\le33}C_m<nC$, covering the coefficient case for
these sizes too. In particular even 99 such families of sizes
at most 33 cost less than $B$ in total. For $34\le m\le39$ use
the fixed-sum count, and for the remaining 217 sizes use the
four-element blocks. The bound for one family per size is
$$
                 34nC+\sum_{m=34}^{39}C_m+217\binom{64}{32},
$$
which gives (1). This rules out $34h$ or more agreements for a
budget-breaking list in the stated union and proves the cutoff
together with attainment.

Run from the repository root with assertions enabled

    uv run --with python-flint python -B scripts/probes/bls_laurent_256.py

The logarithm data have SHA-256
`7f394f0049168db11391b303c0e1a30b88536b59fc447fd81fb1363aa009b65c`.
