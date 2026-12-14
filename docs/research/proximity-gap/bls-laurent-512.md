# An exact cutoff for order-512 Laurent families over BLS

At sixteenth rate on the BLS12-381 scalar field, the families below
can exceed the GRAND budget at **71,303,167** agreements. At
**71,303,168** agreements they have at most
**128,142,144,397,587,821,924,948,779,967,390,922,412** messages
in total, even with arbitrary changes to the received word.
This gives a restricted first failure of **1,002,438,657** errors.
The [unrestricted interval](grand-list-experiments.md#what-still-needs-a-proof)
remains open.

## Families and attainment

Use
$$
\begin{gathered}
 p=52435875175126190479447740508185965837690552500527637822603658699938581184513,\\
 B=\lfloor p/2^{128}\rfloor=154095187621958656428822154526901524485,\\
 n=2^{30},\quad h=2^{21},\quad k=32h,\quad G=\mu_{512},\quad Y=X^h .
\end{gathered}
$$
Scale the coset of size $n$ to $\mu_n$. For each size
$0\le m\le512$ fix **one** choice of polynomials $P(Y),H(X),F(X)$,
$H\ne0$, $\deg F<k$, an integer $a\ge0$ and a nonzero scalar $c_0$.
Choices may differ between sizes. Count distinct messages of degree
below $k$ satisfying
$$
 f(X)=F(X)+H(X)Q(X^h),\qquad Y^aQ(Y)=P(Y)-cL_T(Y),\qquad
 L_T(Y)=\prod_{u\in T}(Y-u),
$$
where $Q$ is polynomial, $T\subseteq G$, $|T|=m$ and $c\in c_0G$.
The upper bound holds over extensions of $\mathbb F_p$ as well,
so it covers any positive interleaving width when the polynomial
obtained by [packing](exchanged-hits.md#1-marked-sets-and-common-columns)
has the displayed form. The received word is shared and unrestricted.

For attainment reserve the label $1$ and choose 33 of the other 511
labels. Some common product occurs at least
$$
 \left\lceil\binom{511}{33}/512\right\rceil
 =18679422690717907147973692250371285634721582691282>B
$$
times. Take $P$ to be one locator in this class, $a=c=c_0=1$,
$F=0$, and $H$ the monic product of the linear factors of $h-1$
sites over $1$. The common constant and leading coefficients give
$\deg((P-L_T)/Y)\le31$. The resulting distinct messages have
degree below $32h$ and agree with $H(x)P(x^h)/x^h$ on all selected
fibres and the $h-1$ reserved sites. Zero padding extends this
example to positive widths.

## Two finite-field lattice tests

We need a bound for $m\le40$ on the number of subsets with a
specified **nonzero** value of $L_T(y)$ at a fixed $y\in G$.
Dividing the labels by $y$ reduces to $y=1$. Following the
[order-256 test](bls-laurent-256.md), put $z=7^{(p-1)/512}$ and
use the 128 primitive units $1-z^r$, $1\le r<256$ odd. The
[certificate](../../../scripts/probes/bls_laurent_512.json) supplies
logarithms $\ell_r$ to base 7. The verifier checks the full
factorization of $p-1$ by trial division of its prime factors,
$7^{p-1}=1$ and $\gcd(7^{(p-1)/q}-1,p)=1$ for every prime factor
$q$. Thus modulo every prime divisor of $p$ the order is $p-1$,
proving primality and primitivity. It checks all logarithms by
exponentiation.

Group the nonzero exponents $j\bmod512$ into inverse pairs
$\{j,-j\}$, setting aside $128,256,384$. The remaining two trees
start at $64$ and $192$. An oriented node $j$ above the leaves
has child representatives $j/2,j/2+256$. Their factors multiply
to $1-z^j$. Reversing orientation multiplies the factor by
$z^{256-j}$. The seven levels in each tree give 254 sites and 64
leaf pairs. The leaves of the two trees have odd indices congruent
to $\pm1$ and $\pm3$ modulo eight respectively.

The vector of leaf multiplicities of one site, ignoring powers of
$z$, is its column of
$$
 A_{rj}=\#\{(\epsilon,v):\epsilon=\pm1,\ 0\le v<9,\
                       j\equiv\epsilon2^v r\bmod512\}.
$$
Indeed the inverse pairs reached by repeated halving are exactly
the primitive pairs satisfying this congruence. The verifier also
checks the factorization modulo $G$ directly. Restrict $A,\ell$
to one tree. For two selections of size at most 40 in this tree let
$w$ be the difference of their indicator vectors. If the products
of their factors have ratio in $G$, then $e=Aw$ satisfies
$$
 \ell^{\mathsf T}e\equiv0\bmod (p-1)/512,\qquad
 e^{\mathsf T}(AA^{\mathsf T})^{-1}e\le\|w\|_2^2\le80 .
$$
The leaves give full row rank, and $A^{\mathsf T}(AA^{\mathsf T})^{-1}A$
is an orthogonal projection.

For each tree the certificate supplies a square integer basis $K$
in rows. Membership in the congruence kernel and the absolute
determinant $(p-1)/512$ divided by the gcd of that modulus and
all restricted logarithms certify the whole kernel by index.
The verifier forms $K(AA^{\mathsf T})^{-1}K^{\mathsf T}$ exactly.
It uses the [rational enclosure](../../../scripts/probes/probe_mu256_joint_transfer.py)
and [integer enumeration](../../../scripts/probes/probe_mu256_joint_transfer.cpp)
on this Gram matrix. In its triangular decomposition round diagonal
weights down in units of $1/1024$ and off-diagonal coefficients
towards zero in units of $1/8192$. For each scaled linear form
subtract the sum of absolute later coordinates from its absolute
value and truncate below at zero before squaring. This gives a
lower bound, so enumeration includes every point of the closed
ellipsoid up to sign. The coordinate caps follow by Cauchy–Schwarz
with the inverse Gram matrix. The two searches visit 29,805,329
and 26,623,731 nodes and find only zero. Thus equality of actual
products within either tree forces equal leaf vectors and then
equal phases modulo 512.

## Collision mass with phases

Use $t=41/250$. In one tree sum $t^{|S|+|U|}$ over ordered pairs
of selections with equal leaf vectors, equal phases and sizes
congruent modulo 16. Allow all sizes for this formal sum. The
following computation bounds it by **12709**.

Use the canonical tree oriented from $64$ and the leaf orientations
obtained by the child rule. Changing the chosen orientation of a leaf
basis factor changes phase by a linear function of the leaf vector,
so equality of phases for equal vectors is unaffected. Multiplication
of all indices by any odd number transports the oriented tree and
multiplies the phases by that same number modulo 512. In particular
both trees have the same mass.

At size character $s\bmod16$ and phase character $b\bmod512$ put
$x=t\exp(2\pi i s/16)$. At the root $a=2^{d-1}$ of a canonical
subtree of depth $d$ put $u=\exp(2\pi i b(256-a)/512)$. The weights
for choosing zero, one or both orientations are
$$
 A_0=1,\quad A_1=x(1+u),\quad A_2=x^2u,\qquad
 B_r=\sum_{i-i'=r}A_i\overline{A_{i'}} .
$$
Let $V_d(b,v)$ count pairs with occupancy difference summing to
$v$ along **every** root-to-leaf path, using these character weights.
Each occupied site contributes one copy of each descendant leaf.
Start with $V_0(b,v)=\mathbf1_{v=0}$. The recurrence is
$$
 V_d(b,v)=\sum_{r=-2}^2 B_r
 V_{d-1}(b,v-r)V_{d-1}((1+512/a)b,v-r).
$$
For $d>1$ the odd multiplier sends the first child representative
to the second and transports all its oriented descendants. For
$d=1$ both children are empty. Keep only $|v|\le2\min(d,7-d)$
since the subtree must realize this difference and the ancestors
must cancel it. Averaging $V_7(b,0)$ over both characters imposes
the two congruences by orthogonality. At 120-bit precision Arb
encloses the real result strictly between 12708 and 12709.

For the actual value and size constraints, fix first the choices
among the three exceptional labels. In each tree group selections
of size at most 40 by actual product and size, giving each selection
weight $t^{|S|}$. The squared norm of this histogram is bounded
by the formal mass by the lattice test. For a fixed total size and
nonzero target the left label determines the right label injectively.
Cauchy–Schwarz and summation over exceptional choices thus bound
the number of supports by
$$
                        C_m=12709(1+t)^3t^{-m}.
$$

If $d$ sites of a tree are forbidden, insert an arbitrary subset of
them in **both** members of each avoiding formal pair. These images
are disjoint and still satisfy all three conditions. The avoiding
mass therefore saves a factor $(1+t^2)^d$. After Cauchy–Schwarz
we save at least $b_0^d$, where $b_0=10133/10000$ and
$b_0^2<1+t^2$. Each forbidden exceptional site saves $1+t>b_0$.
For a forbidden set $J$ the bound becomes
$C_m b_0^{-|J\setminus\{y\}|}$, since the anchor is already absent.
The same bounds apply to $L_T(y)/L_T(0)=\prod_{u\in T}(1-y/u)$
by the bijection $u\mapsto y/u$.

## Extra hits and lost hits

If $\lambda=\deg H\ge k$, only $Q=0$ is possible. If $a>m$,
subtracting two identities shows there is at most one $Q$. Otherwise
put $r=\lceil(k-\lambda)/h\rceil$, so $1\le r\le32$ and $\deg Q<r$.
Call a site with $H(x)\ne0$ changed when its symbol differs from
$F(x)+H(x)P(y)/y^a$, $y=x^h$. A hit there outside the selected
fibres prescribes a nonzero $cL_T(y)$. Every changed site over a
selected label is a lost hit.

For $m=r+1$ the selected fibres and the zeros of $H$ cover at most
$mh+\lambda\le34h-1$. Each message thus needs an extra hit on a
changed site outside those fibres. If $a=0$ the leading coefficient
fixes $c$. If $a>0$ the constant coefficient fixes $cL_T(0)$.
Either way each extra site permits at most $C_m$ supports and each
support determines the message.

Let $J$ contain the $j$ labels with more than 1024 changed sites.
Selections avoiding $J$ can use at most $512\cdot1024$ lightly
changed sites and $jh$ other sites, with the forbidden-set saving
on the latter. Selections meeting $J$ lose at least 1025 hits,
so can be charged at most $nC_m/1025$ by counting extra hits.
The combined bound is $D_*C_m$ where
$$
 D_*=512\cdot1024+h\max_{0\le j\le512}
           j b_0^{-\max(0,j-1)}+n/1025 .
$$
The maximum occurs at $j=76$ and $\lfloor D_*\rfloor=60740305$.
For $m\le r$ the deficit is at least $h+1$, so even allowing all
512 scalings at each extra site costs at most $512nC_m/h<D_*C_m$.

## Completing the sum over sizes

For $m\ge r+2$ the coefficient window fixes the power sums of $T$
at all nonzero indices in $[1-a,m-r-a]$. Indeed the bottom $a$
coefficients of $cL_T$ are fixed, and if $a>0$ division by the
constant gives inverse moments through $a-1$. If $m\ge r+a$
the top coefficients starting at degree $r+a$ fix $c$ and the
ordinary moments through $m-r-a$. This uses Newton's identities
and $p>512$. In all cases the support determines $c$.

* Through size 35 one direction supplies a sum. At 36 and 37 one
  direction supplies a sum and a sum of squares. Apply the
  [four-coset fourth moments](sixteenth-coset-moments.md#fourth-moments-on-four-multiplicative-cosets)
  with activities $z=144/1000$ and $141/1000$ respectively, inverting
  the labels if needed. The moment bounds $z^m$ times the count for
  every size by the same character extraction. Use one plus the
  floored size-34 bound times $z^{34-m}$, with the addition made
  before scaling. Through size 33 this fits within $\lfloor D_*C_m\rfloor$.
* From 38 to 47 one direction gives powers 1, 2 and 3. Split $G$
  into two cosets of $\mu_{256}$. In an equal-moment collision
  within a coset, the indicator difference has squared norm at
  most $2m\le94$. Taking antipodal differences at most doubles
  this. The primitive tests 1 and 3 force the folded vector to
  vanish since $188^{64}<p^2$. Indeed the cyclotomic norm of a
  nonzero fold is divisible by $p$ for each distinct primitive
  test, by splitting modulo $p$ and taking the determinant of
  multiplication. Its absolute value is bounded by the squared
  norm raised to half the folded length by orthogonality and
  arithmetic-geometric mean. The original difference now repeats
  twice. Compress to one copy and use power 2 after dividing out
  that repetition. The next fold vanishes since $94^{32}<p$.
  The difference is constant on each four-site block. At activity
  $y=7/25$ the pair mass on a block is $(1+y^2)^4+2y^4$, for
  difference zero or either sign. Cauchy–Schwarz on the two
  moment histograms gives the bound
  $y^{-m}((1+y^2)^4+2y^4)^{64}$.
* From 48 onwards the interval contains 16 consecutive integers.
  For $i=0,1,2,3$ there are $8/2^i$ of valuation $i$. On the full
  group repeat the norm argument, compressing the $2^i$ copies
  already proved equal. The squared norm of the next fold is at
  most $1024/2^i$ and
  $(1024/2^i)^{128/2^i}<p^{8/2^i}$. The tests after division by
  $2^i$ are distinct primitive indices modulo $512/2^i$. Thus
  differences are constant on each of 32 blocks of size 16.
  Relative to a fixed support each block has at most two choices,
  giving at most $2^{32}$ supports per size.

The size-33 bound is $98992048248566922863413026673020892086$.
Summing through 33 gives $118411540967185314429919888126029732758$.
Including all larger sizes gives the stated Laurent bound below $B$.

## Additional denominators and verification

We may **also include one extra family per size through 40**,
replacing $Y^a$ by a fixed polynomial $D(Y)$ with some $b\in G$
satisfying $D(b)=0$ and $P(b)\ne0$. Then $cL_T(b)=P(b)$.
Through size 38 allow $c\in c_0G$ for a charge $\lfloor512C_m\rfloor$.
For sizes 39 and 40 require either fixed $c$ or fixed $cL_T(0)$
for a charge $\lfloor C_m\rfloor$. These bounds hold before any
hit requirement. For example the size-34 charge for $Y(Y-1)$ with
$P(1)\ne0$ is $5088027477196955106491947729353815$.
Adding the extra charges to the Laurent sum gives at most
$137149995563929156756913504417277443111<B$.
A removable pole does not supply the nonzero anchor value.
Other quotient orders, arbitrary off-grid divisors and unrestricted
unions at the same size remain outside the result.

The [verifier](../../../scripts/probes/bls_laurent_512.py) needs a C++17
compiler and python-flint. Basis generation and discrete-log search
are unnecessary. This is a computer-assisted written proof.

    uv run --with python-flint python -B scripts/probes/bls_laurent_512.py
