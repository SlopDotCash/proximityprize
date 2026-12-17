# A certificate is an interpolation operator

In the [locator pairing](mca-locator-duality.md), the check
polynomials and the messages are multiplied in the same
variable. The product we see is the grid vanisher. Keep
their variables separate. At a physical site $x$ the first
variable now selects a combination of messages, and the
second lets us evaluate it everywhere. The combination
vanishes at $x$. Divide by that one factor.

The polynomials left over are the columns of a projection
onto the code of dimension $k-1$. Thus one certificate has
to reproduce **every** message of the next smaller dimension.
This also holds simultaneously at each divisor of $k$, using
only observations inside the corresponding fibers. The
strength of the statement is that the projection can only
use differences between labels which actually hit the site
that is being used for interpolation.

This note gives an exact correspondence, a consequence for
the set of available triples, a simultaneous choice of the
entries that can be nonzero and a rank bound at an extremum.
The first part works for arbitrary injective grids. No
hypothesis on a near-quotient presentation is needed.

## 1. Keep the two variables separate

Let $G$ have $n$ distinct sites and $2\le k<n$, $N=n-k$.
Let $Z=Z_G$. Consider a bivariate polynomial $P(X,Y)$
satisfying
$$
      \deg_X P\le N+1,\qquad \deg_Y P\le k-1,\qquad
                         P(X,X)=Z(X).                           \tag{1}
$$
For each $x\in G$ define
$$
                   p_x(Y)=\frac{P(x,Y)}{(Y-x)Z'(x)} .
$$
This is a polynomial of degree at most $k-2$ including
when $P(x,Y)=0$. Then
$$
                  h(Y)=\sum_{x\in G}h(x)p_x(Y)
                    \qquad(\deg h\le k-2).                      \tag{2}
$$

Indeed, write $P=\sum_i L_i(X)f_i(Y)$ with the indicated
degree caps. Interpolate $h L_i$ on $G$, which is possible
since its degree is at most $n-1$. Multiply by $f_i$ and sum
to get
$$
  h(Y)Z(Y)=\sum_x h(x)\frac{Z(Y)}{(Y-x)Z'(x)}P(x,Y)
           =Z(Y)\sum_x h(x)p_x(Y).
$$
Cancel $Z$. This is an identity in the polynomial ring, so no
assumption about the supply of nongrid field elements is needed.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaCertificateProjection.lean)
proves the existence of the columns, their individual degree
bound, (2), the output degree for arbitrary input words and
idempotence over any field.

Conversely, every projection of the word space onto $C_{k-1}$
gives polynomials $p_x$ obeying (2) by interpolating its columns.
Set
$$
                 P(X,Y)=\sum_{x\in G}
                    \frac{Z(X)}{X-x}(Y-x)p_x(Y).                 \tag{3}
$$
Evaluation at $X=x$ gives the original columns upon division.
On the diagonal the sum is $Z$ because (2) reproduces the
constant 1. To check the degree in $X$, put
$M_j(Y)=\sum_x x^j(Y-x)p_x(Y)$. For $0\le j<k-2$ these are
zero by (2) for $Y^j,Y^{j+1}$. They are precisely the first
$k-2$ Laurent coefficients of $P(X,Y)/Z(X)$ at infinity,
starting at $X^{-1}$. Hence $\deg_X P\le n-k+1$.
Interpolation at the $n$ sites makes this inverse unique.

There is also a duality. Interchange $X$ and $Y$ in $P$.
The new projection is onto $C_{N+1}$, and equals
$$
                I-D^{-1}\Pi^{\mathsf T}D,\qquad
                D=\operatorname{diag}(1/Z'(x)).
$$
Off the diagonal this is immediate from the divided columns.
On the diagonal the two entries sum to one because the two
partial derivatives of $P$ at $(x,x)$ sum to $Z'(x)$.
Thus transposing the polynomial reverses the directed entries
and complements the rank. No symmetry of the hit sets is
needed.

## 2. Which columns can the masks supply?

Take the masks, distinct challenges $t_i$, folded messages
$f_i$ and complementary locators $Q_i$ of the locator
pairing. For a certificate put
$$
                    P(X,Y)=\sum_i a_i(X)Q_i(X)f_i(Y).           \tag{4}
$$
The certificate equations give (1). At $x$ the coefficients
of this combination are supported on the beneficiaries
$I_x=\{i:x\in S_i\}$ and annihilate $1,t_i$. Consequently
$p_x$ belongs to
$$
     L_x=\left\{
      \frac{\sum_{i\in I_x} b_i f_i(Y)}{Y-x}:
                  \sum b_i=\sum b_i t_i=0\right\}.              \tag{5}
$$
In this formula the factor $1/Z'(x)$ has been absorbed into
the coefficients. The numerator vanishes at $x$ by agreement.
The coefficient space is spanned by the relations on triples
of beneficiaries. Fix two beneficiaries and use one triple
per other label. With fewer than three beneficiaries $L_x=0$.

The difference between a projection satisfying (5) and an
actual certificate is explicit. Choose vectors $b_x$ as in
(5) for the prescribed columns. They lift to a certificate
if and only if one can make these choices so
$$
                 \sum_x x^j b_x=0\quad(0\le j<k-2).             \tag{6}
$$
For the forward direction use the coefficients from (4)
divided by $Z'(x)$ and polynomial interpolation. Conversely
the polynomials $\sum_x b_{xi} Z(X)/(X-x)$ have degree at
most $N+1$ by (6), vanish on the misses of label $i$, and
therefore are $a_i Q_i$ of the permitted degrees. Their two
locator sums are zero identically. Equation (3) gives the
message identity. In particular merely finding an idempotent
with a permissible zero pattern would leave a lifting problem.

### One projection exposing all available edges

At a maximum as in [excess rigidity](mca-excess-rigidity.md),
the possible columns at **any one** site having a miss are
exactly $L_x$. Indeed a change of the column by any element
of $L_x$ prescribes values of the lower relation coordinates
on the hits, after dividing by the nonzero locator values
and accounting for $Z'(x)$. These satisfy the first two
rows of the [local test](mca-locator-duality.md#7-what-must-hold-at-each-physical-point).
The value at one miss can be chosen to satisfy the third
row since its coefficient there is nonzero. Thus a lower
relation realizes the change. It does not change (1).

At a common hit $x$ the possible columns are instead exactly
the elements of $L_x$ with value 1 at $x$. The third row on
a change of column evaluates its value at $x$ by formal
differentiation, since the two affine terms cancel. To see
the normalization directly, $p_z(x)=0$ for $z\ne x$ by (5)
and (2) reproduces the constant. The value must be one.

Write $\Pi_{yx}=p_x(y)$. For $y\ne x$ an entry can be nonzero
exactly when the points $(t_i,f_i(y))$ for $i\in I_x$ do not
lie on an affine line. In the common-hit case this follows
also because the affine slice of $L_x$ with value one spans
$L_x$. If the field has more than $n(n-1)$ elements, one
certificate has **all** these possible off-diagonal entries
nonzero simultaneously. Each forbidden vanishing is a proper
affine condition on the space of certificates. This does
not prescribe their values independently.

For example, if $x,y$ have two common beneficiaries the
edge $x\to y$ can occur precisely if some beneficiary at
$x$ misses $y$. The two shared hits fix the affine function.
This is an exact translation of a combinatorial test into
the support of an interpolation operator.

## 3. The same projection at many dimensions

Let $d\ge2$ divide $k$ and write $k=d\ell$. Choose a
degree-$d$ rational map $\phi=A/B$ giving complete unramified
fibers, finite on $G$. Expand each message uniquely as
$$
                 f_i(Y)=\sum_{j<d}Y^j F_{ij}(A(Y),B(Y))
$$
where $F_{ij}$ is homogeneous of degree $\ell-1$. This is
the [fiber basis](mca-simultaneous-correction.md#the-coordinate-system-on-a-complete-fiber).
Replace $A(Y),B(Y)$ by $A(X),B(X)$ in this expansion in (4)
and call the new kernel $P_\phi(X,Y)$. The diagonal is unchanged
and the bidegree is now at most $(n-d+1,d-1)$. The resulting
operator $\Pi_\phi$ projects onto $C_{d-1}$.

For distinct $x,y$ in the same fiber we have
$$
        (\Pi_\phi)_{yx}=
              (B(x)/B(y))^{\ell-1}\Pi_{yx}.                      \tag{7}
$$
Every column is completely determined by these $d-1$ values.
For a power map the operation just keeps the off-diagonal
entries inside each block and interpolates them as polynomials
of degree at most $d-2$. If $e\mid d$ then applying this
operation again at block size $e$ gives exactly the direct
projection at size $e$. The within-block entries agree and
determine the columns uniquely. All these assertions apply
to arbitrary projections by (3), with the mask restrictions
added when (4) is available.

Define the available columns at scale $d$ by applying the
same within-fiber interpolation rule (7) to $L_x$. Call the
resulting subspace $L_{x,d}$. Each generating triple can be
tested on the fiber alone. If all three labels hit the
whole fiber its contribution is zero.

**Simultaneous independent triples.** For every certificate,
at least $d-1$ sites can be assigned triples of their
beneficiaries whose resulting polynomials are independent
in degree at most $d-2$. In fact the sites can be chosen so
that the principal minor of $\Pi_\phi$ there is nonsingular.
To prove this, write the matrix as evaluation of a monomial
basis times the coefficient matrix of the columns. The
reverse product is the identity by (2). Cauchy–Binet gives
the principal minor. Expand its columns as sums of triple
contributions and use multilinearity. At least one term
is nonzero. More generally, for any collection $A$ of sites,
$$
        \dim\sum_{x\in A} L_{x,d}\ \ge\ d-1-|G\setminus A|.
$$
This follows by accounting for the other columns one by one.
These assertions hold again on every subfamily for which
a certificate survives, in particular after
[any sufficiently cheap deletion](mca-locator-duality.md).

On $\mu_n$ the rotation by $\zeta\in\mu_d\setminus\{1\}$
gives a useful check with signs and weights:
$$
           \sum_{x\in G}\Pi_{\zeta x,x}
             =\sum_{j=0}^{d-2}\zeta^j=-\zeta^{-1}.              \tag{8}
$$
Indeed compose the smaller projection with substitution
$Y\mapsto\zeta Y$ on words. Its image is in $C_{d-1}$,
on which it acts diagonally in the monomial basis. Its trace
is therefore the stated sum, and the entries used on the
left are unchanged. In particular each such rotation has
at least one nonzero directed edge, with the same conclusion
after the permitted deletions.

## 4. What rank of the two-variable polynomial measures

Write $M$ for multiplication by the grid coordinate. In the
word basis this is a diagonal matrix. The entries of the
commutator are
$$
           (M\Pi-\Pi M)_{yx}=(y-x)p_x(y)=P(x,y)/Z'(x).
$$
Hence its rank is precisely the coefficient matrix rank of
$P$. Indeed evaluation on $G$ is injective in both degrees,
and rescaling by the nonzero weights does not change rank.
Let $B=\ker\Pi$. Relative to the direct sum
$C_{k-1}\oplus B$ the commutator is off diagonal. The map
from $C_{k-1}$ to $B$ has rank one since multiplication
raises the degree by just one and the last monomial escapes.
The other off-diagonal block has rank
$\dim(B+MB)-\dim B$, by projecting onto the quotient by $B$.
Thus
$$
                \operatorname{rank} P
                  =1+\dim(B+MB)-\dim B .                        \tag{9}
$$
In particular a kernel invariant under multiplication gives
rank one, whereas kernels gaining many new dimensions have
to use many independent residual messages.

### Recovering multiple independent directions with one certificate

Let $V$ be the span of residual messages
$\sum c_i f_i$ with $\sum c_i=\sum c_i t_i=0$, $s=\dim V$.
Assume a certificate exists. Keep the [shift notation](mca-locator-duality.md#1-an-exact-duality-on-arbitrary-masks)
with $J=\min_i(|S_i|-k)$, $w_j=\dim W_j$ and $K_j$ the
relation kernel. Work over the BLS field. For
$0\le u\le J$ put
$$
              c=w_{-u}-w_{-u-1}
                   \le \left\lfloor\frac{2(N-u+1)}{J-u+1}
                         \right\rfloor .                        \tag{10}
$$
For the inequality, the generic span of $K_{-u}$ has
codimension $c$ by evaluation and division by a linear
factor as in the [pivot argument](mca-minimal-certificates.md#2-the-price-of-an-indispensable-coordinate).
Projection to its pivot coordinates is injective on polynomial
tuples. The missing $c$ coordinates have at least $J-u+1$
dimensions each, giving $w_{-u}\ge c(J-u+1)$. The ambient
pair space gives the numerator.

For $a\in K_{-u}$ form the polynomial $P_a$ of (4).
Its diagonal is zero by the locator identity and the degree
bound. Let $V_0$ be the span in $V$ of all its coefficients
when grouped by powers of $X$, as $a$ varies. Then
$$
                             \dim V_0\ge s-c+2 .                 \tag{11}
$$
In fact every functional on $V$ vanishing on $V_0$ extends
to the full message space. Evaluating the extension on the
$f_i$ gives a constant row $(b_i)$. The row $(b_i Q_i(X))$
annihilates $K_{-u}$ over the rational function field.
Independent such functionals give independent rows modulo
the two locator rows. To check this first divide out $Q_i$
coordinatewise. Independence modulo $1,t_i$ over the
constant field follows by testing all affine-cancelling
combinations of messages. It persists under scalar extension
by a nonzero minor. This proves (11).

Put $l=\min(u+2,\dim V_0)$. Choose $l$ **different** grid
points $x_j$ and short relations $a^{(j)}$ such that
$P_{a^{(j)}}(x_j,Y)$ are independent. In fact, after any
fewer than $l$ choices, some short polynomial is nonzero
modulo the span already chosen. It has degree at most $N-u$
in $X$, and $n-(l-1)>N-u$ for $k\ge2$. Thus some remaining
point increases the span. Using degree at most $l-1$
Lagrange factors, combine the short relations to a single
element of $K_1$ with those slices. Its diagonal is still
zero. Add a scalar multiple to a fixed certificate.
A minor of size $l$ has nonzero highest coefficient in the
scalar, so a choice in the base field gives
$$
             \max_{\text{certificates}}\operatorname{rank}P
                            \ \ge\ \min(u+2,s-c+2).             \tag{12}
$$
The choice can satisfy the generic edge conditions of
Section 2 as well, by avoiding the product of the minor and
the finitely many nonvanishing tests. Their total degree
is below the BLS characteristic.

For $n=2^{30}=2k$, $J\ge16779667$, $u=2531$ gives
$c\le63$. Consequently some certificate has rank at least
$\min(2533,s-61)$ and its complementary space gains at
least that number minus one under multiplication.
No smallness of the original message span is assumed.
The estimate is useful when that span is large. It says
nothing positive by itself for $s\le61$.

## 5. Verification and limits

The [direct test](../../../scripts/probes/probe_mca_certificate_projection.py)
solves for certificates on the 32-site
[sharp examples](mca-minimal-certificates.md), recovers the
two bivariate polynomials, then reconstructs them from the
columns. It checks the dual projections, both ranks in the
commutator identity, the powers $d=2,4,8,16$ and rational
maps $X^{d/2}+\gamma^{d/2}/X^{d/2}$ for a primitive grid
element $\gamma$. The rotation traces and successive
restrictions are checked on the power partitions.
The two bivariate ranks in this replay are 2 and 4.

Besides the main projection theorem,
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaCertificateProjection.lean)
checks the recovered diagonal, vanishing moments, the
commutator formula, uniqueness of restriction from the other
fiber entries and the numerical rank implication. The converse
degree argument, local and global choices of relations, the
passage to the smaller kernels, ranks and traces are written
proofs. These are restrictions on actual witnesses, with no
deduction here of the population ceiling needed for the prize.
