# Escaping the half-rate pole quotient

The [pole palette](pole-palette.md) gives the exact first overflow
within the family below at **three sponsor primes**. In particular,
arbitrary multiplier zeros, arbitrary values on two exceptional fibres
and pooling different path profiles cannot improve its BLS half-rate
certificate. These are restricted optima. The unrestricted first
failure is open. The new obstruction at order 512 also gives a
concrete search for an improved unrestricted ceiling.

Write $n=2^{30}$, $k=2^{29}$, $h=2^{22}$, $B=\lfloor p/2^{128}\rfloor$.
Normalize the smooth multiplicative coset to $\mu_n$, put $Y=X^h$
and $D(Y)=Y(Y-1)$. Fix a monic locator $R$ on 130 distinct ordinary
elements of $\mu_{256}$, excluding $1,-1$, with inverse-pair path
sums seven as in the palette. Allow any $\deg F<k$ and any nonzero
$H$ of degree below $h$. The received symbols are
$$
 F(x)+H(x)R(x^h)/D(x^h)
$$
on ordinary fibres and arbitrary on the fibres over $1,-1$.
Count **all** distinct messages $F+H Q(X^h)$ with $\deg Q\le127$.
An optimum means the first error count at which some choice of these
parameters gives more than $B$ messages. The upper counts also apply
to packed interleavings having this form over an extension, with
scalar $R$ and the original budget. Scalar constructions embed at
any positive width.

| Prime | Gain $g$ above $131h-1$ hits | First failure in the family |
|---|---:|---:|
| BLS12-381 scalar | 131 | 524,287,870 |
| $65497\cdot2^{240}+1$ | 34 | 524,287,967 |
| $118897\cdot2^{238}+1$ | 130 | 524,287,871 |

## Residuals and profile rigidity

At $131h+g$ hits write $L=R-DQ$. This is monic of degree 130 with
$L(0)=R(0)$ and $L(1)=R(1)\ne0$. With $t$ distinct ordinary roots
the hit count is at most $th+h-1+2h$, including all zeros of $H$.
Hence $t=129$ or 130. For $t=129$ the extra root is in $\mu_{256}$
by the constant term and cannot be 1. It repeats an ordinary root
or equals $-1$. In particular all these residuals are scalar.

Let $z$ generate $\mu_{256}$, and $x_j$ count chosen roots in
$\{z^j,z^{-j}\}$, $1\le j\le127$. If the extra root is $-1$,
represent its pole factor $2=(1-z^{64})(1-z^{-64})$ by adding
two to $x_{64}$. Let $T$ be the $64\times127$ path matrix with
rows indexed by odd leaves, root 64 and children $b,128-b$ of $2b$.
Then $T\mathbf1=7\mathbf1$. For the logarithms $\ell$ of $1-z^j$
at the odd leaves, to a primitive base, splitting each factor via
$1-z^{2b}=(1-z^b)(1+z^b)$ and inverting indices up to roots of
unity gives
$$
 \ell^\top T(x-\mathbf1)=0\bmod (p-1)/256 .
$$
Here the reference contributes $7\mathbf1$ by its path condition.
For each prime in the table the verifier excludes every nonzero
integral solution $e$ of $\ell^\top e=0$ modulo this modulus with
$e^\top(TT^\top)^{-1}e\le135$. Since
$T^\top(TT^\top)^{-1}T$ is an orthogonal projection and
$\|x-\mathbf1\|^2\le126+(4-1)^2=135$, the effective profile must
equal the reference profile. Fixing the extra root fixes the
remaining simple profile.

## Pole and opposite values

For a fixed simple occupancy mask let $\epsilon_j=\pm1$ indicate
the orientation at a singleton, zero otherwise. Take the odd $v_j$
as standard basis vectors and set $v_{2b}=(v_b-v_{128-b})/2$.
The map $\operatorname{ev}(v_j)=(1+z^j)/(1-z^j)$ respects this
recursion. For the simple locator $L_T$ of a set of size $t$,
$$
 2L_T'(1)/L_T(1)=t+\operatorname{ev}(S),\qquad S=\sum_j\epsilon_jv_j .
$$
Distinct orientations give distinct vectors. At a shallowest
differing node, multiply a descendant coordinate of the difference
by the number of leaves below the node. Its contribution is $\pm2$
and those below it are multiples of four. If two evaluations agree,
$(S-S')/2$ is in the kernel on $\sum_j\mathbb Z v_j$. The checked
squared-radius-128 exclusion implies $\|S-S'\|^2>512$. Yet
$\|S\|^2\le64(127/64)^2$ by summing the geometric series along a
path. For $m\ge2$ such orientations, summing squared distances gives
$$
 256m(m-1)<m\sum_i\|S_i\|^2-\|\sum_i S_i\|^2\le m^2 127^2/64 .
$$
This fails at $m=65$ and above. A fixed extra root just adds a known
logarithmic derivative.

Ignoring cardinality, the number of simple masks for a constant
path target $a$ at depth $d$ in levels is
$$
 U_0(a)=[a=0],\qquad U_d(a)=\sum_{i=0}^2 U_{d-1}(a-i)^2.
$$
For arbitrary leaf targets it is at most the geometric mean of
$U_d$ on those targets. The one-level case is immediate. Condition
on root digit $i$ and apply induction in each child. Hölder across
all leaves bounds the sum over $i$ of the geometric means of
$U_{d-1}(a-i)^2$ by the geometric mean of their sums. Thus
$M=\max_a U_7(a)=10206486516250019296066673$ suffices.

For $t=130$, the fixed values $L(0),L(1)$ give one joint class.
By [opposite separation](bls-opposite-separation.md#which-units-must-collide)
each physical value of $L(-1)$ identifies a unique sibling-difference
vector. Indeed a collision implies a fourth-power cotangent relation
in 31 coordinates with digits in $[-4,4]$, since the odd sibling
differences agree. The BLS certificate excludes such a relation.
For the two other primes the verifier works even modulo $\mu_{256}$,
using the chord log at $128-j$ minus that at $j$ for the cotangent
at each even $j=2,\ldots,62$. The squared radius needed is 496.
Each vector supplies at most two values by the fixed path sums.

For a vector of population $w$ before imposing the joint class,
one physical opposite label admits at most $w/512+CE$ messages.
Here $C=159868837758$ bounds its masks by the
[tail recurrence](pole-palette.md#why-the-radius-cutoff-suffices).
In the [sign calculation](pole-palette.md#can-choosing-the-signs-separately-improve-the-gain),
a singleton flip contributes $(128-j,1)$ modulo $(256,2)$.
At fixed mask the specified two values determine at most one sum.
For $\omega=\exp(2\pi i/256)$ Fourier inversion bounds the error
per mask by
$$
 \frac1{512}\sum_{(b,c)\ne(0,0)}
 \prod_{j=1}^{127}\max(1,|1+(-1)^c\omega^{bj}|)
 \le E=827888100757795642 .
$$
The maximum allows any subset of singleton indices. The verifier
encloses cosines by reflection and the positive half-angle formula
on a $2^{-64}$ mesh, rounds each factor upward by integer square
root and sums the products before rounding up.

## Counting the two exceptional fibres

Let $J=\lfloor h/(g+1)\rfloor$. When $H(x)\ne0$, a hit above 1 fixes
$Q(1)$ and therefore $L'(1)$. Above $-1$ it fixes $L(-1)$.

* For $t=130$ allow $64Mh$ messages using any such pole hit.
  All others need at least $g+1$ nonzero-multiplier opposite hits,
  because the ordinary roots and multiplier zeros give at most
  $131h-1$ hits. There are at most $J$ such labels.
* For $t=129$ even granting the entire opposite fibre there are
  at most $131h-1$ hits before nonzero-multiplier pole hits.
  At most $J$ pole values occur at least $g+1$ times. Allow
  $255J\cdot64M$ messages across the extra-root choices.

Let $W_J$ sum the largest $J$ entries after duplicating every
vector population for the two possible signs. The total bound is
$$
 \lfloor W_J/512\rfloor+JCE+64M(h+255J).                  \tag{1}
$$
The verifier uses the [palette histogram](pole-palette.md#exact-counting)
through difference cost five. The last included weight exceeds the
tail bound $372530555104058235897641154300542976$ in each run.
Conversely take the least $K$ whole vectors with total above $256B$.
A largest joint class exceeds $B$. Use one of its locators for $R$,
choose $H$ vanishing at $h-1$ pole sites and assign $g=\lfloor h/(2K)\rfloor$
opposite sites per label. This gives $131h-1+g$ hits and proves the
adjacent failure in the table.

## Why changing the lift is constrained

Over any sponsor field consider two presentations
$$
 F_i(X)+H_i(X)\frac{R_i(X^{h_i})}{X^{h_i}(X^{h_i}-a_i)}
$$
with dyadic $h_i\mid n$, $h_i\le n/32$, monic $R_i$ of degree
$k/h_i+2$, $R_i(0)R_i(a_i)\ne0$ and $a_i\ne0$. Use the same degree
conditions on $F_i,H_i$ as before, with $h_i$ replacing $h$.
Even allowing changes on two fibres each, a common word makes
the rational functions equal. Their cross-difference numerator
has degree at most $k+2h_1+2h_2+\max(h_1,h_2)-1$, below the
$n-2h_1-2h_2$ common ordinary sites. The terms at infinity of
degree at least $k$ are exactly $X^kH_i$, forcing common $H$.
The pole order at zero now fixes $h_i$ and at least one genuine
pole over $a_i$ survives because $\deg H<h_i$. Thus $a_i$ is
fixed too. The reference difference is divisible by $Y(Y-a_i)$
since $H$ cannot cancel either whole fibre, and its quotient has
degree at most $k/h_i-1$. The translation gives the same message
family.

For the original centre any degree-below-$k$ message agreeing on
128 full ordinary fibres is already in the model. Interpolate
$R(y)/D(y)$ at the 128 quotient points to obtain $Q$ and use
$128h=k$ roots. For partial fibres let $E_f$ be the ordinary hit
set, $P=f-F$ and $\lambda$ a primitive $h$th root. The polynomial
$H(X)P(\lambda X)-H(\lambda X)P(X)$ has degree at most $129h-2$.
If $|E_f\cap\lambda^{-1}E_f|\ge129h-1$ it vanishes identically,
so $P/H$ is rational in $X^h$. Its reduced denominator divides
$H$, hence must be constant by degree. This also puts $f$ in the
model.

## The first finer lift

Take $Z=X^{h/2}$ and $\deg H\ge h/2$. A candidate
$f=F+H Q(Z)$ must have $\deg Q\le254$. The monic polynomial
$$
 W(Z)=R(Z^2)-Z^2(Z^2-1)Q(Z)
$$
has degree 260, zero coefficients in degrees 1 and 259, constant
$R(0)$ and $W(1)=W(-1)=R(1)$. Suppose at least 259 distinct
ordinary elements of $\mu_{512}$ are roots, excluding $\pm1,\pm i$.
The constant term forces the remaining root into $\mu_{512}$.
Write $m_j$ for the multiplicities at $s^j$ for a generator $s$,
$b_j=m_j-m_{j+256}$ for $0\le j<256$, $b(X)=\sum b_jX^j$
and $r=\sum b_j^2$. The two missing coefficients give
$b(s)=b(s^{-1})=0$. If $b=0$, then $W$ and $Q$ are even and the
original model applies.

**For every sponsor prime, nonzero imbalance requires $r\ge18$.**
Let $\zeta$ be a primitive complex 512th root and $\alpha=b(\zeta)$.
It is nonzero for $b\ne0$ by the degree of $\Phi_{512}$.
The two distinct reductions force $p^2\mid N(\alpha)$.
Orthogonality of the power basis over the primitive complex roots
and AM–GM give $|N(\alpha)|\le r^{128}$. Since
$15^{128}<p_{\rm BLS}^2$ and $r$ has the parity of 260, only
$r=16$ needs checking.

The product of the roots lies in $\mu_{256}$, so the exponent sum
is even. Thus $b(1)$ and $b'(1)$ are even. Expansion at one gives
$(1-\zeta)^2\mid\alpha$ since $2$ is a unit times
$(1-\zeta)^{256}$, hence $4p^2\mid N(\alpha)$.
In $\beta=\alpha\bar\alpha$ the constant power-basis coefficient
is 16. The nonconstant coefficients occur in opposite pairs at
$j,256-j$ by reality. They cannot all vanish since $p$ divides the
norm. For the 128 real embeddings put $u_i=\beta_i/16-1$.
Orthogonality gives $\sum u_i=0$ and $\sum u_i^2\ge128\cdot2/16^2=1$.
If some $u_i\ge1$, AM–GM on the rest bounds
$\prod(1+u_i)$ by $2(126/127)^{127}<4/5$, since
$(1+x)(1-x/127)^{127}$ decreases for $0<x<127$.
Otherwise $\log(1+u)\le u-u^2/4$ on $(-1,1]$ bounds the
product by $\exp(-1/4)<4/5$. Consequently
$|N(\alpha)|<(4/5)16^{128}<4p^2$, impossible.

## A larger model outside an exceptional set

For primes $p\ge p_{\rm BLS}$ admitting this grid, outside fewer
than $2^{208}$ primes, the following restricted optima hold when
the integer budget belongs to the indicated inclusive interval.
Allow all original messages, and also the finer messages just
described with at least 259 distinct ordinary roots and either
$r\le88$ or at least 243 split ordinary antipodal pairs. A split pair
has exactly one member in the simple ordinary root set.
The prime-specific table above has no such exceptional-set hypothesis
and makes no assertion that its primes avoid this exceptional set.

| Gain | Budget from | Budget through | First failure |
|---:|---:|---:|---:|
| 34 | 337832167474487118225807625722443845157 | 340283617490781243233875184527394553998 | 524,287,967 |
| 115 | 169558983806997340872971024433598193183 | 170144217773324287546796401588934799226 | 524,287,886 |
| 130 | 154311775372220337386834599058715481073 | 154339395530006632285999421807114006906 | 524,287,871 |
| 131 | 153415213633959597740414789932448246030 | 154102513698017114067110113036570963464 | 524,287,870 |

For each row take respectively $K=61317,18159,16013,15981$.
The upper budget is one less than the guaranteed palette list
size. The lower budget uses (1) with 64 replaced by one, plus a
reserve of $2^{110}$. Three counts justify these changes.
Throughout, each prime and primitive-root reduction at which a
nonzero algebraic integer vanishes contributes a factor of the prime
to its norm. Indeed these are distinct degree-one primes since the
cyclotomic polynomial splits with simple roots. In the real subfield
identify inverse roots.

### Generic separation for the original model

For a tree with $d$ levels let $u_d$ count the attainable path
vectors with digits $0,1,2$, and $v_d$ count their intersection with
the translate by one in every coordinate. Along any all-ones line
the possible offsets form an integer interval. Intersect the child
intervals and then add the root digit. Thus
$$
 (u_1,v_1)=(3,2),\qquad
 (u_{d+1},v_{d+1})=(3u_d^2-2v_d^2,\ 2u_d^2-v_d^2).
$$
Indeed before adding the root there are $u_d^2$ vectors and
$u_d^2-v_d^2$ nonempty lines, each gaining two vectors.

There are at most $129u_7$ profile comparisons including no extra
root, any inverse pair, or the $-1$ correction. In the complex
order-256 field write $\xi$ for the primitive root and
$U_j=(1-\xi^j)(1-\xi^{-j})$. Compare $\prod U_j^{x_j-1}$ with
one, clearing negative powers. This tests the squared pole value
since the constant term is fixed, $U_{64}^2=4$, and
$U_{2b}=U_bU_{128-b}$. Thus each profile needs only one comparison.
Distinct profiles give a nonzero difference by
[dyadic chord independence](quarter-dyadic-parity.md#independence-of-the-dyadic-cyclotomic-factors).
The cleared terms involve at most 129 factors each, so conjugates
are bounded by $2^{259}$ and there are at most 130 incidents per
comparison since $p>2^{254}$.

For the derivative, count distinct formal sums with digits $-1,0,1$
in the $v_j$. Let $c_d$ be their count and $i_d$ their intersection
size with their translate by the root vector. Then
$$
 (c_1,i_1)=(3,2),\qquad
 (c_{d+1},i_{d+1})=(3c_d^2-i_d^2,\ 2c_d^2).
$$
The three translates of the child product by $-v,0,v$ use a
half-step $v$ of the child-root difference. Odd multiples of this
step are outside the child lattice by the denominator at any leaf.
The two extremes intersect in $i_d^2$ points. Translating the union
by $v$ leaves exactly the two common middle translates in the
intersection. Odd cotangents are independent by the verified
positive Gram determinant of the power-basis rows
$\sum_{k=1}^{127}\xi^{jk}$ for odd $j$. Every cotangent is integral,
with the analogous sum ending at half the order of $\xi^j$ minus
one. Hence nonzero half-differences have conjugates of magnitude at
most $127^2$, giving at most seven incidents per vector. Outside
these incidents a derivative fixes the orientation on a fixed mask.

The opposite tests use at most $9^{31}$ vectors. Every nonzero
comparison is nonzero in characteristic zero by the BLS separation
certificate after reduction. Clearing the fourth-power denominators
and negative exponents gives a conjugate bound $2^{497}$ and at
most 250 incidents per vector. All three families are stable under
relabelling by odd powers of $\xi$ up to signs or inversions, which
permute the tree, preserve the reference profile and preserve the
difference box. Thus each failing prime costs 128 incidents, for
a total prime bound
$$
 (130\cdot129u_7+7c_7+250\cdot9^{31})/128<2^{179}.
$$

### Small imbalances at order 512

Suppose $0<r\le88$. First separate vectors satisfying
$\bar\alpha=\zeta^j\alpha$ for some $j$. For fixed $j$, negacyclic
reflection permutes the 256 coordinates by $i\mapsto-j-i\bmod256$
with signs, with at most two fixed coordinates and at most 128 pairs.
At most one coordinate can have magnitude two, since only one root
can repeat. This coordinate has to be fixed. Each fixed coordinate
has at most five choices and at most 44 pairs are nonzero with two
choices each. Since $88^{128}<2^{4\cdot254}$, these cases account
for at most
$$
 3\cdot512\cdot25\sum_{j=0}^{44}\binom{128}{j}2^j
$$
exceptional primes.

For all other vectors the 512 real projections
$\gamma_t=\zeta^t\alpha+\zeta^{-t}\bar\alpha$ are **distinct and
nonzero**. Equality at two distinct rotations would give
$\bar\alpha=\zeta^{t+u}\alpha$, and a zero gives the same type of
reflection with a sign. All vanish under the chosen reduction by
the two moment equations. Write
$$
 \gamma_t=2a_0+\sum_{j=1}^{127}a_j(\zeta^j+\zeta^{-j}),\qquad
 q_t=2a_0^2+\sum_{j=1}^{127}a_j^2 .
$$
The coefficient bounds are $|a_0|\le2$, $|a_j|\le3$, by pairing
the rotated coefficients. Orthogonality gives mean squared
conjugate $2q_t$. Since $\zeta^{128}=i$, the parallelogram identity
gives $q_t+q_{t+128}=2r$.

Give each projection weight two below cost 88, one at 88 and zero
above. Pairing rotations at distance 128 within each four-cycle
gives total weight at least 512. For
$$
 P_R=[x^{\le R}] (1+2x^2+2x^8)(1+2x+2x^4+2x^9)^{127},
$$
the total available weight of nonzero projections is at most
$P_{88}+P_{87}-2$, with both parities included. Each such projection
has real norm at most $176^{64}<2^{508}$ and can therefore vanish at
only one prime and real embedding. Relabelling a bad support provides
the same argument at every one of the 128 real embeddings. The
resulting prime bound is $(P_{88}+P_{87}-2)/(128\cdot512)$.

### Widely split supports

For $t=259,260$ simple ordinary roots and $w\ge243$ split pairs
there are
$$
 \binom{254}{w}2^w\binom{254-w}{(t-w)/2}
$$
supports, with unsuitable sizes contributing zero. Multiply by 512
at $t=259$ for the remaining root and sum to get $N_{\rm wide}$.
The imbalance remains nonzero and $r\le260$ even with the extra
root. Thus $260^{128}<2^{5\cdot254}$ permits at most four incidents
per labelled choice. A residual determines the polynomial uniquely.
A prime allowing at least $2^{110}$ such messages therefore supplies
at least $256\cdot2^{110}$ incidents by relabelling. The number of
such primes is at most $4N_{\rm wide}/(256\cdot2^{110})<2^{206}$.
Adding the four integer bounds, including the two small-imbalance
cases separately, gives less than $2^{208}$.

## Constructive test for the next site

At BLS fix one admissible $R$ and choose $H$ with $h-1$ zeros over
the pole. Search 260-element ordinary sets on $\mu_{512}$ whose
monic locators $W$ obey
$$
 W(0)=R(0),\quad W(\pm1)=R(1),\quad
 \sum_{\rho}\rho=\sum_{\rho}\rho^{-1}=0.
$$
These conditions suffice to recover a polynomial $Q$ of degree
at most 254 by division by $Z^2(Z^2-1)$. There is no need to
discard even locators. Use vertices labelled by the possible
$W(i)$ on one side and $W(-i)$ on the other, with one edge per
distinct locator. Allocate nonnegative integer site counts to
vertices, at most $h/2$ in total on each side. Each assigned site
uses the symbol determined by the corresponding value of $Q$.
If more than $B$ edges have endpoint counts summing to at least
132, the centre gives $130h+h-1+132$ hits, reducing the actual
failure ceiling by one. In particular at least
$673365030491816013801958421535308809$ qualifying edges must come
from locators with nonzero imbalance by (1) at BLS. The order-512 bounds do not
establish this packing. Other possibilities include 257 or 258
ordinary roots, smaller multipliers, or messages outside both
quotient forms.

## Verification

The [verifier](../../../scripts/probes/fourth_order_lists/quotient_escape.py)
uses the [order-512 logarithms](../../../scripts/probes/bls_laurent_512.json)
for BLS. For the other two primes base 3 has full order at every
prime divisor by the checked complete factorization of $p-1$,
proving primality. Binary digit extraction and an odd-part table
supply the logarithms. All logarithms are checked by exponentiation.
The [lattice routines](../../../scripts/probes/probe_mu256_joint_transfer.py)
check kernel indices, unimodular changes and rational enclosures
for the [integer search](../../../scripts/probes/probe_mu256_joint_transfer.cpp).
For the two new derivative lattices the row Hermite basis spans
$64v_j$, checked by integral coordinates, and the evaluation kernel
is taken in that basis. BLS uses its
[existing derivative certificate](mca-pole-derivative.md#excluding-modular-collisions-at-bls).

| Prime in table order | Profile nodes | Derivative nodes | Opposite squared length floor | Bound (1) |
|---|---:|---:|---:|---:|
| BLS | 5,426,738 | 29,748,996 | 4,009 | 153421822591466840415020196105366215677 |
| $65497\cdot2^{240}+1$ | 3,573,971 | 27,976,441 | 25,611 | 337853215712078878658198986733603682994 |
| $118897\cdot2^{238}+1$ | 4,950,995 | 43,559,808 | 24,496 | 154318424009791403882127523128920073010 |

Search sizes can vary with basis reduction. Only the verified
exclusions enter the proof. Run with a C++17 compiler and assertions
enabled from the repository root.

    uv run --with python-flint --with fpylll --with cysignals python -B scripts/probes/fourth_order_lists/quotient_escape.py
