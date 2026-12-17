# A determinant that loses rank at the other reductions

The [pole-pair test](mca-pole-pairs.md) used a lattice at a given
pole. For an unknown pole it is tempting to work over the complex
numbers and then specialize. But equality modulo one prime does not
supply equality at the conjugate roots. There is a useful reversal of
this idea. Construct **one minor that stays nonzero at a chosen
reduction**. Arrange for the *shape* of the same matrix to force
large rank losses at many other reductions. Their combined divisibility
can exceed the size of the minor. No transfer of an individual
zero between conjugate roots is needed.

The application here is to a possible pair of stationary poles or
two fixed logarithmic moments. It gives a restriction on the rational
affine span of the masks, as well as a height theorem that does not
mention masks. The different reductions exploit one fixed split prime.
This is a way of recovering several tests of the same object in the
spirit of the [December abc preprint](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf).
The argument below is elementary and independent of its conclusions.

## 1. A short interval cannot contain the values of a quadratic

Let $p>2^{254}$ be prime with $256\mid p-1$. Suppose $S$ contains
at least 255 of the 256th roots of unity in $\mathbb F_p$. If a
rational function of degree at most two over this field has no poles
on $S$ and all its values there lie in the image of **one interval
of integer diameter less than $2^{75}$**, it is constant.

### The measurement

Choose an intact coset of the subgroup of order $n$ for $n=8,16$
or 128, as required. Absorb the coset representative into the
argument and choose integers $y_j$ in the interval lifting the values
of $P/Q$ at $\omega^j$, for $0\le j<n$, with $\omega$ of order $n$.
Take $P,Q$ coprime. Put $m=n/2$ and take $C\subset\mathbb Z/n$ of
size $m$. Let $\xi$ be a primitive complex $n$-th root of unity.
The columns of the matrix are
$$
          (\xi^{jc})_{j=0}^{n-1},\qquad
          (y_j\xi^{jc})_{j=0}^{n-1},\qquad c\in C .
$$
At the reduction $\xi\mapsto\omega^s$ for any odd $s$, multiply each
row by $Q(\omega^j)$, then invert the Fourier evaluation. The rank
is the dimension spanned in $\mathbb F_p[X]/(X^n-1)$ by
$$
                    X^{sc}Q,\quad X^{sc}P\qquad(c\in C).
$$
This uses the same $y_j$ at every reduction.

Let $d_s$ be lower bounds for the deficiencies. Suppose at the
identity reduction there is a nonzero minor $D$ of order $n-e$
containing every unweighted column, $e=0$ or 1. Then
$$
 p^{\sum_s(d_s-e)_+}\ \le\ |N(D)|\
 \le\left(n^{(n-e)/2} 2^{74(m-e)}\right)^m.                    \tag{1}
$$
For the lower bound, represent the minor as an integral block
matrix by replacing each entry by its multiplication matrix on
$\mathbb Z[\xi]$. Its determinant is the norm by diagonalization
over $\mathbb C$. Modulo $p$ the same block matrix splits into
the $m$ reduced minors because $X^m+1$ has $m$ distinct roots.
The nullity is at least the sum in (1), so Smith normal form gives
the divisibility. For the upper bound, center the $y_j$ at their real
midpoint by column operations and use Hadamard at each embedding.

### The generic quadratic

Put $v_i=(Q_i,P_i)$ for the coefficient rows and
$\Delta_{ij}=\det(v_i,v_j)$. Suppose $\Delta_{01}\Delta_{12}\ne0$.
Use $n=16$ and
$$
                     C=\{1,3,5,7,8,10,12,14\}.
$$
At $s=1$ the determinant is nonzero. Order coefficient rows
$1,\ldots,16$ cyclically. From the low end, the column pairs
starting at $1,3,5,7$ use their first two rows in succession.
From the high end the pairs starting at $14,12,10,8$ use their
last two. This gives, up to sign, $\Delta_{01}^4\Delta_{12}^4$.

Any $T\subseteq sC$ forces at least
$2|T|-|T+\{0,1,2\}|$ deficiency. Use the following sets and
their negatives for $-s$. Reflection does not change the size of
the sumset since the three shifts are symmetric about 1.

| $s$ | $T$ | Loss |
|---:|---|---:|
| 1 | empty | 0 |
| 3 | $3,4,5,8,9,10$ | 2 |
| 5 | $2,3,5,6,8,9$ | 2 |
| 7 | $1,2,3,4,5,6,7,8$ | 6 |

In total the loss is at least 20, whereas (1) gives
$2^{5080}<p^{20}\le2^{4992}$.

### A quadratic ramified at zero or infinity

Assume degree two, $v_1\ne0$ and $\Delta_{01}\Delta_{12}=0$.
Interchanging zero and infinity if needed, arrange $\Delta_{12}=0$.
Rank two and the actual degree imply that the span of $P,Q$ is
$\langle1,bX+aX^2\rangle$, $ab\ne0$. This choice of basis affects
only the rank computation. The unweighted columns of the original
matrix are independent because they are distinct Fourier characters.

Use $n=128$ and
$$
                C=\{1,3,\ldots,63\}\cup\{64,66,\ldots,126\}.
$$
Reindex the coefficient rows by $r=s^{-1}\bmod128$. After removing
the coordinate span indexed by $C$, the remaining columns are
$b e_{c+r}+a e_{c+2r}$ modulo that span. Reflection about $127/2$
preserves $C$, so consider just the odd $1\le r<64$. We claim
$$
                   d_s\ge \min(r,|64-2r|).
$$
For $r<32$, take the two boundaries of the half intervals. At each
distance $\max(0,3r-64)<j\le r$ before the boundaries exactly one
of the two positions belongs to $C$. Denote it by $c$. Then
$c+r,c+3r\in C$ and $c+2r\notin C$, by parity in the next half.
The columns at $c,c+r$ project onto the same single coordinate.
The pairs are disjoint, which proves the bound. For $r>32$ the
surviving positions of the first shift are contained in those of
the second. Indeed a first shift survives when it stays within the
half, in which case shifting its starting point back by $r$ crosses
a boundary into $C$. The second shift has $2(64-r)$ surviving
positions by counting boundary crossings. This proves the claim.

At $r=1$ all columns except $c=63$ have distinct surviving first
positions. Their only additional surviving second position is zero,
different from all those first positions. This proves rank 127 and
allows a nonzero 127-minor containing all 64 unweighted columns by
basis extension. The sum of the lower bounds over the 32 odd
$r<64$ is $121+50+512=683$. With reflection and the omitted
column the exponent in (1) is at least $2(683-32)=1302$. Thus
$2^{330708}<p^{1302}\le2^{326816}$.

### The remaining cases

If $v_1=0$ in degree two, square an intact order-16 coset and
use the resulting degree-one function on an order-8 coset.
For degree one take $n=8$ and $C=\{1,3,4,6\}$. The coefficient
space is $\langle1,X\rangle$. The deficiencies are
$|C\cap(C+r)|=1,3,3,1$ for $r=1,3,5,7$. Use a seven-minor
containing all four unweighted columns. Now (1) gives
$2^{1016}<p^4\le2^{930}$. This completes the height theorem.

## 2. Short relations on every 39 positions

Return to $p=p_{\rm BLS}$, $L=\lfloor p/2^{128}\rfloor-40$.
Let $\mathcal F$ be $L$ binary masks of length 255 of equal weight,
with each nonzero signed difference determining its ordered pair.
Section 1 of the [pole argument](mca-pole-pairs.md) gives precisely
this situation in the dimension-three case.

Delete any $j$ positions and put $n=255-j$. Project to the other
positions, retaining the labels. Let $M$ be the largest multiplicity
of a projected signed difference among ordered **distinct** labels,
including possible zero differences. For integers $r,d$ with
$d>2r(n-r)/n$ and $V=\binom nr$, one has
$$
 M\sum_{i=0}^{\lfloor d/2\rfloor}
       (d-2i)4^i\binom ri\binom{n-r}i
 \ \ge\ \frac{L^2V}{2^n}\left(d-\frac{2r(n-r)}n\right)-dL .     \tag{2}
$$

For each binary center take all projected words at distance exactly
$r$. If there are $m$ of them and $a_k$ disagree with the center in
position $k$, their ordered distance sum is
$2\sum a_k(m-a_k)\le 2r(n-r)m^2/n$ since $\sum a_k=rm$.
Count ordered pairs with weight $d$ minus distance. Sum over centers
using $\sum m=LV$ and $\sum m^2\ge (LV)^2/2^n$. This gives the
lower bound after subtracting $dLV$ for the diagonal and dividing
by $V$. For the upper bound discard negative contributions.
There are at most $4^i\binom n{2i}$ signed differences at distance
$2i$, each realized at most $M$ times. Each such pair lies in
$\binom{2i}i\binom{n-2i}{r-i}$ common spheres. Substitution and
cancellation give (2).

With $(j,r,d)=(39,21,40)$ we get $M\ge2$. Subtract the two full
signed differences. This gives a nonzero relation supported on the
39 positions, with entries from $-2$ to 2, in the **integer span**
of mask differences. At $(47,19,36)$ we get $M\ge5281$. These
different ternary completions have affine dimension at least eight
over $\mathbb Q$, since a coordinate projection to the affine
dimension can be chosen injective and $3^7<5281$.

## 3. An affine restriction over the rationals

Let $D$ now denote the integral matrix of all differences from one
base mask. Suppose the modular kernel of $D$ contains three independent
vectors $\mathbf1,g,h$, and **every** nonconstant linear combination
of these is the evaluation of a rational function of degree at most
two on the punctured grid, with no poles there. For example one may
take the two weights $1/(a-x),1/(b-x)$ at distinct stationary poles
off the grid in the base field. Another example is $1/(a-x)$ and
$1/(a-x)^2$ from two fixed logarithmic jets. Infinity is handled by
$x$ and $x^2$ or by inversion.

**Then $\dim_{\mathbb Q}\ker D\ge3$.** In other words, in addition
to cardinality there are at least two independent rational equations
on the masks. This conclusion does not assert that both prescribed
modular equations lift.

Choose a maximal set $J$ containing no support of a nonzero vector
in the integer row span of $D$ with entries in $[-2,2]$. Put
$b=|J|\le38$. For each $i\notin J$ choose a relation $v$ on
$J\cup\{i\}$ by maximality. Then $v_i$ is nonzero. Define an
integral $255$ by $b$ matrix $C$ with $C_J=2I$ and rows
$C_i=-2v_J/v_i$ elsewhere, hence entries bounded by four.
Any invariant $w$ over $\mathbb Q$ or $\mathbb F_p$ satisfies
$2w=Cw_J$. Consequently the kernels of $D$ and $DC$ are isomorphic
over each field, using $C$ in one direction and restriction followed
by division by two in the other.

An $r$-row minor of $DC$ of order $r\ge1$ is bounded by
$$
 H_r=\sqrt{r+1}
   \left(\frac{255(r+1)}{4r}\right)^{r/2}
   \left(16(255-b)+4\right)^{r/2}.                              \tag{3}
$$
Indeed the chosen rows of $D$ are the edge vectors of a simplex
on $r+1$ binary words. Center the words at their mean to form a
matrix $Y$. The sum of its squared entries is at most $255(r+1)/4$
by the binary variance bound. The edge matrix is $BY$ where $B$
takes differences from the base and $\det BB^\top=r+1$. The product
of the largest $r$ singular values of $Y$ is bounded by AM–GM.
Each selected column of $C$ has squared norm at most $16(255-b)+4$.
The determinant of a pairing of two sets of vectors is bounded by
the product of their volumes by Cauchy–Binet and Cauchy–Schwarz.
These estimates give (3).

For $1\le r<b\le38$ we have $H_r<2^{332}<p^2$. Rank can drop by
at most one modulo $p$, since a larger drop would make every
full-rank minor divisible by $p^2$. Thus the rational kernel has
dimension at least two.

Suppose it has dimension exactly two. The modular kernel then has
dimension exactly three, and $DC$ has rational rank $r=b-2\ge1$.
Take $r$ independent rows of $DC$ and append the first coordinate
row to obtain a $(b-1)$ by $b$ matrix. The last row is independent
since the preceding rows annihilate $\mathbf1$. Its signed
maximal minors form a nonzero null vector $z$. Each minor is
divisible by $p$ since the first $r$ rows lose rank on reduction.
In particular $u=Cz/p$ is an integral invariant. It is nonconstant
because $z_1=0$ and $C_J=2I$.

The difference $u_i-u_k$ is, up to sign and division by $p$, the
determinant obtained by appending $C_i-C_k$ to the minor construction.
Expand at the first coordinate row. The earlier volume bound now
uses one extra edge $e_i-e_k$ of length $\sqrt2$ and one extra
column of $C$. Hence
$$
                 \operatorname{diam}u\le
        H_r\sqrt{2(16(255-b)+4)}/p <2^{75}.                      \tag{4}
$$
In particular the reduction is nonconstant. The three given vectors
span the modular kernel, so the reduction has the degree-two
description. Section 1 contradicts (4).

The contribution of the rank calculation is that the entire
compression range up to 38 is covered. A single minor tested at
one reduction would require much smaller coefficients.

## 4. How many geometric poles could survive?

We can also run the sphere count without deleting any positions.
This bounds a single exceptional set for **all** possible families
on the same grid. The pole pair may be off-grid and need not be
rational. Use $n=255,r=32,d=58$ and $V=\binom{255}{32}$. For
$1\le i\le28$ define
$$
 w_i=(58-2i)\binom{2i}i\binom{255-2i}{32-i},\quad
 N_i=\binom{255}{2i}\binom{2i}i,\quad
 T=\left(58-\frac{64\cdot223}{255}\right)
          \frac{L^2V^2}{2^{255}}-58LV .
$$
A surviving family supplies distinct signed differences of total
weight at least $T$, assigning $w_i$ to differences with $i$ positive
and $i$ negative entries. The universe of such differences at $i$
has size $N_i$. In fact more than $2^{154}$ of the realized
differences must have $15\le i\le28$, by subtracting $\sum_{i<15}N_iw_i$
and dividing by the largest remaining individual weight.

For a difference $h$ write $F_h=\prod (X-x)^{h_x}$, of degree $i$,
and put
$$
           U=\sum_{i=1}^{28}(i-1)N_iw_i,\qquad
           S_0=\sum_{i=1}^{28}\binom{127}{i}2^iw_i .
$$
A stationary pole is a critical point of every corresponding $F_h$.
There are at most $2i-2$ such points for each function by the
homogeneous derivative determinant, nonzero since $i<p$.
The number of possible stationary poles is therefore at most
$2U/T<2^{59}$.

For a distinct pair of coinciding poles the equation $F_h(x)=F_h(y)$
holds. Divide out the diagonal to get a correspondence of bidegree
$(i-1,i-1)$ on the product of projective lines. Neither projection
is constant on a curve component because $F_h$ has finite fibers.
The diagonal itself is no longer a component by separability.

Fix one irreducible component. The functions equal on its two
projections form a proper subfield of $K(X)$ containing a nonconstant
function. By Lüroth's theorem this is $K(\phi)$ for some $\phi$ of
degree $e\ge2$. For $F_h$ belonging to it the numerator and denominator
divisors are unions of complete unramified fibers, since their
multiplicities are one. At most $\lfloor255/e\rfloor$ complete
unramified fibers lie in the grid, and $2i/e\le i$ are selected.
Even allowing arbitrary choices of signs, there are at most
$\binom{127}{i}2^i$ such functions, by monotonicity of binomial
coefficients up to the middle. Thus the total weight of second
correspondences containing that component is at most $S_0$.

At any surviving ordered pair, for each realized first correspondence
take a component through the pair. There is at least $T-S_0$ weight
of realized second correspondences meeting that component properly.
Conversely, sum over all components of each first correspondence,
counting only proper intersections with the second. Their number
for degrees $i,j$ is at most $2(i-1)(j-1)$ by the bidegree
intersection formula. Counting both orders of the two poles gives
at most $U^2/(T(T-S_0))<2^{116}$ possible unordered pairs.

These are bounds on cardinalities of exceptional loci. They do not
provide an efficient enumeration of the loci or exclude an individual
point in them.

## Verification and scope

The [exact check](../../../scripts/probes/probe_mca_conjugate_ranks.py)
uses integer and rational arithmetic for (1)–(4), the shift witnesses
and the incidence bounds. The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaSphericalCompression.lean)
proves the sphere distance estimate, the local weight and its
aggregation, and the three final comparisons of exponents.
The Fourier minor construction, kernel compression, bidegree
argument and their applications are written proofs. The
higher-dimensional rational kernel case, general multiplicative
invariants and the passage to arbitrary common degrees remain open.
