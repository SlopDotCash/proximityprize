# A stretched exponential saving at two extra agreements

**Update.** [Pairing finite coefficient boxes](dyadic-boxes.md)
improves the exponent below to $1/5$ by replacing the transfer
of short relation matrices. The locator and Jacobian arguments
on this page are used in the stronger proof.

Let $n=2^\ell$, $k=n/d$ for $d\in\{2,4,8,16\}$, and let $p$ be
any prime with $n\mid p-1$. On any multiplicative coset of size $n$
over $\mathbb F_p$, let $L(t)$ count the largest possible list at
$t$ or more joint agreements, at any fixed positive interleaving
width. Write
$$
 P=\frac1n\binom n{k+1},\qquad J=\min(n,\log_2 p).
$$

**Theorem (written proof).** Uniformly over the rates, widths and
received words, as $n$ grows,
$$
 L(k+2)\ \le\ P\,2^{-\Omega(J^{1/6})}.
 \tag{1}
$$

In particular, for a sufficiently small absolute $c>0$ and all
sufficiently large dyadic lengths, the first error count at which
the list exceeds $B=\lfloor p/2^{128}\rfloor$ is **exactly $n-k-1$**
throughout
$$
 P\,2^{-c n^{1/6}}\le B<P .
 \tag{2}
$$
This extends the [stabilizer bound](dyadic-stabilizer-all-fields.md)
for arbitrary centres. It requires no bound on an annihilator degree.
The field sizes in (2) grow exponentially in $n$. These intervals
do not reach the named 256-bit benchmarks at length $2^{30}$.

The [puncture method](dyadic-punctures.md) can retain a number
of errors polynomial in $J$. First we measure the rational
dimension of the gradient coordinates. Two low ranks at different omissions
would put many distinct powers of a root of unity among the ratios
of two small vector spaces. Second, short odd powers already recover
a useful fraction of the dimension through the Galois action and a
lattice count. We count the free coordinates of a tuple only among the sites
actually present in its column.

## A bound on ratios of two rational spaces

Fix $M=2^v\ge 4$, a primitive complex $M$th root $\zeta$,
$K=\mathbb Q(\zeta)$ and $D=[K:\mathbb Q]=M/2$. If $U,V$ are
rational vector subspaces of $K$ of dimensions $u,w$, then
$$
 \#\{a\bmod M:\zeta^a U\cap V\ne0\}\le 2uw .                  \tag{3}
$$

Take all $D$ embeddings as coordinates and extend scalars to
$\mathbb C$. A rational basis of $U$ gives a $D\times u$ matrix
$A$ of rank $u$, since the power basis gives a Vandermonde matrix.
Suppose $u>0$. Galois conjugation permutes its row indices transitively
and preserves independence. The translates of any one basis
are bases and the average
of their incidence vectors is $b=(u/D,\ldots,u/D)$.

There are positive diagonal row scalings such that the orthogonal
projection onto the scaled column space has diagonal arbitrarily
close to $b$. Here is a proof. For $x\in\mathbb R^D$ put
$A_x=\operatorname{diag}(e^{x_i/2})A$ and
$$
 F(x)=\log\det(A_x^*A_x)-b\cdot x.
$$
By Cauchy–Binet the determinant is a sum of
$|\det A_I|^2 e^{\sum_{i\in I}x_i}$ over row bases $I$.
Some basis in the orbit above has exponent at least $b\cdot x$,
so $F$ is bounded below. Minimize $F(x)+\epsilon\|x\|^2$.
The minimizer has $\epsilon\|x\|^2\le F(0)-\inf F$ and
$\nabla F(x)=-2\epsilon x\to0$ as $\epsilon\downarrow0$.
Differentiating the log determinant gives
$\nabla F=\operatorname{diag}(A_x(A_x^*A_x)^{-1}A_x^*)-b$.

Apply the same scaling to both spaces and write $Q_U,Q_V$ for
their orthogonal projections. Multiplication by $\zeta^a$ becomes
a diagonal unitary $Z^a$ with distinct characters, commuting with
the scaling. Each nonzero intersection contributes at least one
to $\operatorname{tr}(Q_V Z^a Q_U Z^{-a})$, since this trace is
the sum of squared projection lengths of an orthonormal basis of
$Z^a U$ in the scaled coordinates. All terms are nonnegative. By
character orthogonality their sum over $a$ is
$$
 M\sum_i (Q_U)_{ii}(Q_V)_{ii}\longrightarrow Muw/D.
$$
Only the first diagonal must approach a constant, since the second
has nonnegative entries summing to $w$. This proves (3), including
the trivial zero-dimensional case.

## Short relations after reduction

Choose $2\le s\le n-k-2$, $M=2^v\mid n$, $v\ge2$, and put
$$
 R=(s+1)!\prod_{j=0}^s\binom sj,\qquad
 A=4sR,\qquad H=(2s)! A^{2s}.
$$
Assume $p>H^D$ and reduce $\zeta$ to an element $\xi$ of order $M$
in $\mathbb F_p$. Any nonzero sum of at most $H$ signed powers
of $\zeta$ remains nonzero under this reduction. Indeed, each
conjugate has modulus at most $H$ and a vanishing reduction would
make the nonzero integer norm divisible by $p$.

Let $i<s$ pairs $(X_j,Y_j)$ be fixed over any extension of
$\mathbb F_p$. For how many $\tau\in\langle\xi\rangle$ can there be
integers $|b_j|\le A$ with
$$
 0\ne\sum_{j=1}^i b_j X_j,\qquad
 \sum_{j=1}^i b_j Y_j=\tau\sum_{j=1}^i b_j X_j \ ?             \tag{4}
$$
There are at most $2i^2$. To see this, fix one witness per $\tau$
and use its equality as a homogeneous linear equation on $2i$
unknowns. Lift each $\tau=\xi^a$ to $\zeta^a$. The coefficient matrix
has the same rank before and after reduction. This remains true
when appending any one of the linear forms required to be nonzero.
Every minor expands into at most $(2i)! A^{2i}\le H$ signed powers.
Thus each appended form increases the rank also over $K$. The
solution space over this infinite field contains a single point
avoiding the finitely many corresponding hyperplanes. Apply (3)
to the rational spans of its first and second groups of coordinates.
This includes $i=0$, when (4) is impossible.

We will use (4) to pick ordered distinct sites with pairs
$(X_j,Y_j)=(\lambda_j,\tau_j\lambda_j)$, $\lambda_j\ne0$.
At each step exclude every next $\tau$ satisfying (4) for the
prefix. This excludes repeated sites too. For a tuple of length $s$
so selected, **no matrix of integers of absolute value at most $R$
and rational rank at most $s/2$ has both rows**
$(\lambda_j)_j,(\tau_j\lambda_j)_j$ **in its row span after
reduction and scalar extension**. Take independent rows over
$\mathbb Q$ and apply them to $\{0,\ldots,A\}^s$. Their number of
possible joint outputs is at most
$(2sRA+1)^{s/2}<(A+1)^s$. A difference of two inputs gives a
nonzero integral kernel vector of height at most $A$ for the
whole matrix. Its last nonzero coefficient survives reduction.
Applying this relation to both rows gives (4) for the prefix
before that coefficient, since its product with the corresponding
$\lambda_j$ is nonzero.

## Short powers and Jacobian rank

For a finite set of row vectors $\mathcal E\subset K^s$, expand
each row in the power basis of $K$ to obtain $D$ rational rows.
Let $m$ be the rational rank of the resulting matrix. Equivalently
$m$ is the rank over $K$ of all Galois conjugates of $\mathcal E$,
by invertibility of the embedding matrix. Write $\sigma_a$ for the
automorphism raising $\zeta$ to $\zeta^a$ for odd $a$.

Assume $2\le s\le M/2$. Put $h=\lceil\sqrt{Ms}\rceil$ and let
$S$ consist of the odd integers in $[1,h]$. For $m\ge s/4$ the
rank $z$ on just the blocks $\sigma_a(\mathcal E)$ for $a\in S$ is
at least
$$
              r=\left\lceil\frac{s}{3000}\right\rceil .        \tag{5}
$$
We prove this using the distribution of ratios of short odd integers.
In this section the group is $\Gamma=(\mathbb Z/M)^\times$, of order $D$.

**Balancing the blocks.** Keep $m$ independent columns of the full
stack of conjugates. The omitted columns are combinations of the
retained ones on the whole stack, so this preserves every restricted
row rank. Regard the result over $\mathbb C$. Translates of a row
basis are bases by Galois conjugation. Their average counts in each
block equal $m/D$. Repeat the log determinant argument of (3) with
one scaling $e^{x_g/2}$ for the whole block $g$. Cauchy–Binet now
uses the block counts of each basis as its exponent vector. Normalize
the resulting matrix $A_x$ on the right by $(A_x^*A_x)^{-1/2}$.
Writing $B_g$ for the normalized blocks, the matrices $B_g^* B_g$
are positive semidefinite and sum to the identity. The derivative
of $F$ in $x_g$ is $\operatorname{tr}(B_g^*B_g)-m/D$. Thus the traces
tend to $m/D$. By compactness pass to limits $P_g$ satisfying
$$
        P_g\succeq0,\qquad \sum_g P_g=I_m,\qquad
        \operatorname{tr}P_g=m/D .
$$
The rank of a sum over any subset of blocks is at most its original
restricted rank, by vanishing of the larger minors. In particular
the sum over each $gS$ has rank at most $z$.

**An overlap estimate.** For $t\in\Gamma$ define
$$
 n_t=\#\{(a,b)\in S^2:b=ta\bmod M\},\qquad
 C_t=\sum_{g\in\Gamma}\operatorname{tr}(P_g P_{gt}).
$$
Positive semidefiniteness gives $0\le C_t\le m^2/D$ since each
term is at most the product of the traces. Also $\sum_t C_t=m$.
Apply Cauchy–Schwarz to the eigenvalues of each sum on $gS$ and
expand the squares to get
$$
 \frac{|S|^2m^2}{D z}
 \ \le\ \sum_g\operatorname{tr}\left(\left(\sum_{a\in S}P_{ga}\right)^2\right)
 \ =\ \sum_t n_t C_t .
$$

Let $\ell_t$ be the shortest nonzero sup norm in the integer lattice
$b\equiv ta\bmod M$. It is at most $\sqrt M$ by pigeonholing
$b-ta$ for $(a,b)\in\{0,\ldots,\lfloor\sqrt M\rfloor\}^2$.
The determinant of a shortest vector with any of the counted
pairs is a multiple of $M$ of absolute value at most $2h\ell_t$.
Equal determinants give points on one line. There are at most
$1+4h\ell_t/M$ lines, each containing at most $1+h/\ell_t$
points by separation along the coordinate of maximal displacement.
Consequently
$$
 n_t\le 1+5h/\ell_t+4h^2/M .
$$

For $0<K_0<M$, at most $8K_0^2$ elements $t$ have $\ell_t\le K_0$.
In a nonzero witnessing pair both entries are nonzero, and their
2-adic valuations coincide, say at $j$. There are at most
$(2K_0/2^j)^2$ pairs at this valuation and at most $2^j$ choices
of $t$ per pair. Sum the geometric series. With $T_0=\sqrt{D/m}$,
split the sum of $C_t/\ell_t$ at $T_0$. The part above $T_0$ is at
most $m/T_0$. On each shell $(T_0/2^{j+1},T_0/2^j]$ it is bounded
by $16T_0\,2^{-j}m^2/D$. It follows that
$$
 \sum_t\frac{C_t}{\ell_t}\le 33m^{3/2}/\sqrt D,\qquad
 \sum_t n_t C_t\le m+165h\,m^{3/2}/\sqrt D+4h^2m/M
              \le 168 h^2m/D .
$$
The last inequality uses $h\ge\sqrt{Dm}$. Since $|S|\ge h/2$,
we get $z\ge m/672\ge s/2688$. This proves (5).

**Counting by the Jacobian.** Suppose given any finite set of polynomials $F$ over $K$ of total
degree at most $s$ in $s$ variables. For a tuple $T$ of $M$th roots
where they vanish, let $\mathcal E$ be their logarithmic gradients
$(T_j \partial_j F(T))_{j=1}^s$. If $m\ge s/4$, then the equations
$$
        (\sigma_a F)(Z_1^a,\ldots,Z_s^a)=0,\qquad a\in S
$$
vanish at $T$ with Jacobian rank at least $r$. Indeed the
logarithmic gradients are $a\,\sigma_a(\mathcal E)$ and each
coordinate of $T$ is nonzero. In particular the equations have
degree at most $sh$.

If the entries of the tuple are drawn from a fixed set of $z_0$
different $M$th roots and are distinct, the number of such tuples
is at most
$$
             \binom sr (sh)^r (z_0)_{s-r}.                    \tag{6}
$$
Here $(z)_j$ denotes a falling factorial. Choose $r$ independent
Jacobian columns, then fix the other $s-r$ entries. The restricted
equations have full Jacobian rank at each of the counted tuples.
Over $\mathbb C$, take $r$ linear combinations retaining this
rank at all of those finitely many points at once. Each required
determinant is a nonzero polynomial in the combination coefficients.
All these points are isolated zeros of the resulting square system,
so the affine Bézout bound gives at most $(sh)^r$, even in the
presence of other components of positive dimension.

## What one puncture records

Normalize the grid $G$ by scaling and pack the rows into a single
word $y$ over $\mathbb F_p(Z)$ by using different powers of an
indeterminate. This preserves equality of messages and every
joint hit. Write $L_T(X)=\prod_{a\in T}(X-a)$ for a set of sites.
A column consists of a $(k+s+1)$-set $U\subset G$ and one coset
$C=c\langle\xi\rangle$ of size $M$ in $G$. Fix one representative
$c$ per coset. Consider the ordered tuples of $s$ distinct sites
$u_j=c\tau_j$ in $U\cap C$ that are exactly the errors of some
message $f$ on $U$. Such a tuple determines its message, because
$k+1$ other sites are hits.

On polynomials of degree at most $s$ put
$$
 \Phi_U(F)=\sum_{u\in U}\frac{y(u)F(u)}{L_U'(u)} .
$$
Subtracting $f$ from $y$ does not change the functional, since
$\deg(fF)\le |U|-2$ and Lagrange interpolation gives zero in
degree $|U|-1$. Thus in any nonempty column the functional is
nonzero (interpolate on the $s$ errors) and annihilates every
tuple locator.

Use the coefficient rows of $\prod_j(X-\tau_j)$ for **all** the
tuples of this column. The common scaling is an invertible linear
change of coordinates. The rows have rank $q\le s$ over
$\mathbb F_p$, by the functional above and invariance of matrix
rank under extension. Fix $q$ basis rows and $q$ pivot columns.
Adjoin a variable locator row $\prod_j(X-Z_j)$, and for each
nonpivot column form the determinant on the pivots and this column.
Lift the roots in the fixed rows and the tuple by $\xi^a\mapsto\zeta^a$.
The resulting polynomials over $K$ are the equations $F$ used
in (6). Each determinant evaluated at a tuple expands as at most
$R$ signed roots, by expanding each coefficient and the determinant.
It vanishes over $K$ by the norm bound since its reduction is zero.
The logarithmic gradients at the lift have integral power-basis
coefficients of absolute value at most $R$. Every variable appears
with exponent at most one in each term, and reducing powers using
$\zeta^{M/2}=-1$ does not increase the number of terms.

Call a tuple counted if the rational rank $m$ of this gradient
expansion is at least $s/4$. For the original functional applied
to the unscaled locator, its logarithmic derivative row in the
$\tau_j$ lies in the span of that same expansion matrix after
reduction and scalar extension. Indeed, as linear forms in the
adjoined coefficient row the pivot determinants span the full
annihilator after reduction. Each has a different nonpivot entry
with the same nonzero pivot minor up to sign. Express the scaled
functional in this basis and differentiate. Evaluation of a
power-basis expansion at $\xi$ takes a linear combination of its
rational rows, which here are integral.

## Two omissions force a counted tuple

For each message with at least $k+2$ hits, mark a fixed set $A_0$
of exactly $k+2$ hits. On one coset, for an error $u=c\tau$ set
$$
                 \lambda(u)=\frac{u(y(u)-f(u))}{L_{A_0}(u)} .
$$
It is nonzero. Select an ordered tuple of $s$ errors in this coset
by the rule following (4). Omit one hit $x\in A_0$ to make the
column $U=(A_0\setminus\{x\})\cup\{u_1,\ldots,u_s\}$.
The derivative row of the preceding paragraph has entries
$$
                     -\lambda(u_j)(u_j-x).
$$
This follows by evaluating the differentiated locator at the
errors. Its $j$th derivative contributes only at $u_j$, with
the factor $-u_j L_{\{u_1,\ldots,u_s\}}'(u_j)$ there.

If two different omissions both failed the rank test, stack
the two integral expansion matrices. Their combined rational
rank would be less than $s/2$. Their reduced row span contains
both derivative rows, hence by subtraction and scaling also
$(\lambda(u_j))_j$ and $(\tau_j\lambda(u_j))_j$. This contradicts
the choice of the tuple. Consequently at least $k+1$ omissions
give counted tuples. This argument does not require the two
columns to have the same basis or even the same rank.

## The finite estimate

Let $b=n/M$ and assume $2\le s\le M/2$ and
$\eta=M(n-k-s-1)/n-2s^2>0$. Then
$$
 \boxed{
 L(k+2)\le
 \frac{\binom nk}{\binom{k+s+2}k}+
 \frac{\binom n{k+s+1}}{(k+1)\eta^s}
 \binom sr(sh)^r
 \frac{(M)_{s-r}(k+s+1)_{s-r}}{(n)_{s-r}} .}              \tag{7}
$$

Any $k$ hits determine a unique message. Counting $k$-subsets
therefore gives the first term for messages with at least $k+s+2$
hits. Every remaining message has at least $n-k-s-1$ errors.
If a coset has $e$ errors, the greedy rule gives at least
$(e-2s^2)_+^s$ ordered tuples, by (4). Summing this convex lower
bound over cosets gives at least $b\eta^s$ tuples. Each supplies
at least $k+1$ different columns. The column and ordered tuple
recover the message, and then the omission from the fixed marks,
so no incidence is counted twice.

In the opposite direction, apply (6) with $z_0=|U\cap C|$.
For a fixed coset, the sum of $(z_0)_{s-r}$ over all $U$ equals
$$
 \binom n{k+s+1}(M)_{s-r}
       \frac{(k+s+1)_{s-r}}{(n)_{s-r}},
$$
by first choosing the ordered free entries and then requiring
them to be present. Cancelling $b$ gives (7). Replacing $z_0$ by
$M$ before summing could lose a factor exponential in $s$.

## Choice of scales

Here are explicit constants, so the lower endpoint in (2) can be
evaluated without an asymptotic convention. Set
$$
 s=\left\lfloor(J/2^{46})^{1/6}\right\rfloor,\qquad
 M=\text{least power of two at least }2^{40}s^3 .
$$
Assume $s\ge 2^{16}$. Then $2^{46}s^6\le J\le n$, so $M$ divides $n$.
From $\binom sj\le 2^s$ and $a!\le a^a$ we have
$$
 \log_2 H
 \le 2s\big(\log_2(2s)+\log_2(4s)+(s+1)\log_2(s+1)+s(s+1)\big)
 \le 16s^3 .
$$
Thus $D\log_2 H<J$. All the characteristic and size hypotheses
hold. Write $\rho=k/n$ and put
$$
 x=1-\frac{\eta}{(1-\rho)M}
   \le \frac{2(s+1)}n+\frac{4s^2}M .
$$
We have $2sx\le1$ and $2s^2/n\le1$, in particular $\eta>0$.
The second term of (7) divided by $P$ is at most
$$
 \frac{n}{k+1}
 (1-x)^{-s}(1-s/n)^{-s}
 \binom sr\left(\frac{sh}{\rho M}\right)^r .
 \tag{8}
$$
Indeed the factor from the two binomials involving $n$ and
the free hits equals $(n-k-1)_s/(k+r+1)_r$ before the denominator
$(n)_{s-r}$. Each reciprocal power in (8) is at most two by
Bernoulli's inequality. Using $\binom sr\le(\mathrm e s/r)^r$
and $h\le2\sqrt{Ms}$, the remaining product is at most
$$
       \left(\frac{32\mathrm e\,s^2}{r}\sqrt{\frac{s}{M}}\right)^r
       \le\left(\frac{32\cdot3000\cdot\mathrm e}{2^{20}}\right)^r
       \le 2^{-r}.
$$
This bounds (8) by $64\cdot2^{-r}$. The first term in (7) divided
by $P$ is
$$
 \frac{n(k+1)}{(n-k)\binom{k+s+2}{s+2}}
 \le 2n\left(\frac{16(s+2)}n\right)^{s+2}\le 2^{-s}
$$
since $n\ge512(s+2)^2$. Combining these estimates gives the finite
version of (1),
$$
                 L(k+2)/P\le65\cdot 2^{-s/3000}\le 2^{-s/6000}.
$$

For (2), take **$c=2^{-23}$ and $n\ge 2^{148}$**. We have
$\binom n{k+1}\ge(n/(k+1))^{k+1}\ge2^{n/32}$, since
$k+1\le n/\sqrt2$ and $k\ge n/16$. Consequently the lower budget
endpoint in (2) implies
$\log_2 p\ge\log_2 B\ge n/32-\log_2 n-2^{-23}n^{1/6}\ge n/64$.
This gives $s\ge2^{16}$ and $s\ge n^{1/6}/1024$. Then
$s/6000\ge 2^{-23} n^{1/6}$, giving safety at $k+2$ hits.

At $k+1$ hits group the monic locators on the normalized
grid by their constant coefficient. There are at most $n$ such
coefficients. For a largest class with common value $c$, the
centre $(X^{k+1}+c)/X$ and messages $(X^{k+1}+c-L_T(X))/X$
give at least $P$ distinct words of degree below $k$ agreeing
on their sets $T$. Repeat the row for any positive width.
This proves failure at the adjacent grid point. The interval
contains the previously established [polynomial budget windows](dyadic-punctures.md#savings-and-a-nonempty-budget-interval)
for sufficiently large $n$.

## Checks and scope

[Lean proves the short-kernel lemma and the two-omission inequality](pp26-pigeonhole.md).
The formal lemma even permits $A=2sR$ and gives strict rank greater
than $s/4$ for all but at most one omission under the stated row-span
and tuple hypotheses. A separate [semilinear rank theorem](pp26-galoisrank.md)
gives an alternative product-set estimate. The block and lattice
argument for (5) remains written.

The [companion check](../../../scripts/probes/probe_dyadic_gradient.py)
exercises the ratio estimate, the two-omission argument, the
short-power rank inequality and the finite counting factors.
These are regression tests for a written proof. They cannot
certify the universal geometric or asymptotic arguments in Lean.
