# Projecting the tangent directions of moving secants

Fix $n=2^{30}$ and a prime $p$ with $n\mid p-1$. Impose the extra
size bounds in the table. In particular all rows apply in the sponsor
range $2^{254}\le p<2^{256}$ with this divisibility. On **any** coset
of the length-$n$ multiplicative subgroup there is an explicit word
for each row on which the [free forward contact](kernel-slicing.md)
kernel is zero at every positive multiplicity $m$, through slot $r$,
at discounted degree $\Delta<m\lambda$.

| Rate | Extra condition | Target $A$ | $q$ | $d$ | $K$ | $c$ | $M$ | $r$ | $\lambda$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | $p>2^{240}$ | 549,453,955 | 32 | 16 | 3 | 2 | 8 | 52 | 549,548,783 |
| 1/4 | $p>2^{144}$ | 278,921,216 | 32 | 8 | 10 | 3 | 3 | 92 | 278,971,645 |
| 1/8 | none | 142,606,336 | 64 | 8 | 14 | 2 | 4 | 127 | 142,635,462 |
| 1/16 | none | 71,303,168 | 128 | 8 | 31 | 2 | 4 | 280 | 71,316,315 |

The word is fixed independently of $m$ and of the support of the
equation. The proof allows dependencies among all the site conditions.
It gives an obstruction to interpolation. The unrestricted list
threshold remains open. This is a written argument with an
[exact arithmetic replay](../../../scripts/probes/fourth_order_lists/varying_secants.py).

## One multiplicity budget

Use $h=n/q$, $t=d+1$, $D=dh-1$, $B=D+2h$, $N=r+1=Kt+c$.
Work on the subgroup and transport by input scaling for cosets.
Fix a primitive $q$-th root $\zeta$. Take all $t$-sets $S$ of nonzero
exponents modulo $q$ of sum $1$, with $L_S(Z)=\prod_{i\in S}(Z-\zeta^i)$.
For $L_*$ use exponents $1,\ldots,d$ and $1-d(d+1)/2\bmod q$.
Let $H=(X^h-1)/(X-1)$. As in [moving secants](moving-secants.md), use
$$
 y(x)=H(x)L_*(x^h)/x^h,\qquad
 f_S=H(X)(L_*(X^h)-L_S(X^h))/X^h.
$$
The messages lie in $V=H F[X^h]_{<d}$ and have hit polynomials
$H L_S(X^h)$ of degree $B$. We can extend the field freely.

Suppose a nonzero $Q$ with the stated contact and degree exists.
Over $F(X)$ let $e$ be its order along the jet space of $V$, and
$j_S$ its order at the jet of $f_S$. Both are ordinary ideal orders,
computed by Taylor coefficients without factorials. Put
$$
 v=\lambda/(D-r),\qquad \ell=(B-\lambda)/(2h+r),\qquad u=t/(q-1).
$$
We use a single distribution on the phase, constructed below, for
which every nonzero polynomial on $V$ has mean multiplicity at most
$u$ times its degree. Then
$$
 j_S\ge e,\qquad j_S>m\ell,\qquad
 \mathbb E j_S\le (1-u)e+umv.                                    \tag{1}
$$
Indeed one nonzero normal coefficient of degree $e$ has degree at most
$mv-e$ along $V$, since every slot costs at least $D-r$. At every
$f_S$ that coefficient has order at least $j_S-e$. The strict lower
bound follows from [hit-polynomial division](moving-conormals.md#a-common-family-and-hit-polynomial-division),
applied separately to each $S$ without making the minimum-order
selection there. Specifically, for $j=j_S$, $L=L_S$ this gives a
nonzero polynomial $\mathcal R(X,U)$ homogeneous of degree $j$ in the
$N$ coordinates of $U$, satisfying
$$
 \deg_X\mathcal R<\tau=(2h+r)j-m(B-\lambda),\qquad
 \mathcal R\in I(W(X^h))^e,\qquad
 W(y)=\left\{\frac{P(T)}{L(yT)}\bmod (T-1)^N:\deg P<d\right\}.
$$
Here $\tau>0$ is necessary. The moving ideal is taken over the
function field.

## A polynomial on the tangent quotient

Let $\Sigma_i$ be the closure of sums from $i$ independently varying
spaces $W(y)$. Write $b=j-e$. By
[interpolation at moving nodes](moving-secants.md#interpolation-at-moving-nodes)
the multiplicity of $\mathcal R$ everywhere on $\Sigma_K$ is at least
$$
 \mu=\max(0,\lfloor j-Kb-\tau/h\rfloor+1).
$$
Indeed a partial of order $a\le j-Kb-\tau/h$ on the interpolating
vector has degree below $\tau+(K-1)h(j-a)\le Kh(e-a)$, with $Kh$
zeros of order at least $e-a$.

Take a generic sum $z$ of $K-1$ such terms, adjoining independent
parameters to the constant field. Let $U_0$ be the image of the
differential of this parametrization. It has dimension $(K-1)t$,
and $1,T,\ldots,T^{t+c-1}$ form a basis of the quotient $E_0$ by
$U_0$. Indeed before truncation take numerator $1$ in each block
and generic disjoint pole sets. The node directions have genuine
double poles, and the numerator directions have independent simple
parts. Adding the polynomial directions preserves independence.
Clearing all squared denominators gives polynomials of degrees
at most $2(K-1)t+t+c-1<p$. The
[common-centre argument](moving-secants.md#differential-rank-before-and-after-truncation)
gives independence on $N$ jets at a generic centre by the Wronskian
of a basis of distinct degrees. Rescaling the centre to $1$ preserves
the polynomial space and changes the nodes by a common factor.
Independence therefore holds generically for truncation at $1$.

Let $P$ be the first nonzero Taylor part of $\mathcal R$ at $z$,
of degree $s$. It descends to $E_0$. To see this, vary the parameters
linearly in a formal variable $a$, giving $z(a)=z+aw+O(a^2)$.
The parts below $s$ vanish identically at the generic parameters,
hence also at $z(a)$. Computing the coefficient of $a^s$ in
$\mathcal R(z(a)+av)$ at the two centres gives $P(v+w)=P(v)$ for
every differential direction $w$. This gives actual translation
invariance in arbitrary characteristic.

Along each generic projected $W(y)$ the multiplicity of $P$ is at
least $\mu$. Indeed all Hasse partials of $\mathcal R$ of orders below
$\mu$ vanish on $z+W(y)$. Extract their homogeneous parts of degree
$s$ minus the corresponding order about $z$. Along the particular
projected $W(X^h)$ we also have multiplicity at least $s-b$ when
positive. By homogeneity $P(v)$ is the coefficient of $a^{j-s}$ in
$\mathcal R(v+az)$, so at most $j-s$ factors of the moving ideal
can be lost. Passage to the quotient preserves these claims by
choosing linear coordinates along and transverse to $U_0$.

## A simultaneous linear section

Use $M-1$ independent generic constant nodes and one node $X^h$.
For the projected spaces $W_i$ write $A_i=W_i^\perp$ in $E_0^*$.
Call a locator good if each $A_i$ has dimension $c+1$ and
$$
 \dim\sum_{i\in J} A_i\ge c|J|+2 \qquad (|J|\ge2).              \tag{2}
$$
Generic rank tests apply since $X^h$ is transcendental over the
other parameters.

Under (2), a homogeneous polynomial of degree $s$ with multiplicities
$m_i$ along the $W_i$ satisfies $s\ge\sum m_i$ if nonzero.
Choose $c$ generic forms from each $A_i$. They are independent even
upon adjoining one extra generic form from each of any two distinct
blocks. Indeed for each such demand every subcollection spans at least
its requested dimension. For the independent representatives criterion,
repeat each space according to demand. Induct on the number of copies.
If a proper nonempty subcollection spans exactly its size, first solve
there and then in the quotient by its span. Otherwise choose one nonzero
vector for a copy and quotient by it, since every remaining subcollection
has a spare dimension. Generic choices work simultaneously by openness.

On the common kernel of the $cM$ forms the $W_i$ now cut distinct
hyperplanes. These kernels sweep a dense set. At a point of one valid
kernel outside those hyperplanes, the chosen forms in each block span
$A_i\cap v^\perp$ for that point $v$. Bases of these intersections can
be chosen rationally near $v$ by eliminating a coordinate nonzero on
$v$, and validity persists on an open set. Thus one may restrict the
polynomial to a valid kernel through a point of nonvanishing. The
distinct linear factors divide that restriction to the specified
powers, proving the claim.

Consequently $(M-1)\mu+\max(0,s-b)\le s$, and so $(M-1)\mu\le b$.
With $J=K+1/(M-1)$ this says
$$
 j<J(j-e)+\tau/h,\qquad
 j>\frac{Jh e+m(B-\lambda)}{(J+1)h+r}.                         \tag{3}
$$

## Certifying good locators

Write $L(T)=\sum l_iT^i$ with zero padding. Degenerate the remaining
nodes to $\epsilon v_i$ for independent $v_i$. In the quotient basis
above, multiply coordinate $a$ by $\epsilon^{-a}$ and use numerators
$\epsilon^j T^j$, $0\le j<d$. The limiting columns are the series
of $T^j/L(v_iT)$ at zero through degree $t+c-1$. Indeed each term
of degree $a$ originally has factor $\epsilon^a$, so terms of degree
$\ge t+c$ contribute only positive powers even after reducing modulo
$(T-1)^N$, projecting and scaling. The limit has full column rank
$d$ by triangularity. Its annihilator imposes vanishing of product
coefficients in degrees $d,\ldots,d+c$ after multiplying by $L(v_iT)$.
Up to row scalings the matrix is
$$
 (l_{d+a-k}v_i^{-k})_{0\le a\le c,\ 0\le k\le d+c}.
$$
Full column rank permits lifting these annihilator bases by elimination
at a unit minor, so lower bounds on stacked ranks persist generically.

Use $l_i=l_0(-1)^i e_i$ with $e_i$ elementary symmetric on the
**inverses** of the roots of $L$. Apart from row and column scalings
and node factors the columns are windows $(e_i,\ldots,e_{i+c})$ with
$i=d-k$. Middle starts thus range from $1$ through $d-c-1$.
The first and last blocks of $c+1$ columns must each be independent
for our test. In addition select $M-2$ ordered disjoint middle blocks
of $c$ independent columns apiece. These suffice for (2). For $a\ge2$
nodes take both end blocks and $a-2$ middle blocks, choosing a nonzero
square minor per block from rows of its assigned node. In the combined
minor assign the smallest selected column indices first to the first
node, then the next smallest to the second, and continue. This uniquely
minimizes the successive exponents of the independent $v_i^{-1}$, up
to permutations within blocks. Its coefficient is a signed product
of the nonzero minors.

One end is triangular with diagonal $e_0$ up to reversal. The other
after dividing by $e_t$ per row is
the Toeplitz determinant for $h_{c+1}$ on the original roots, up to
sign. Indeed $e_{t-i}/e_t$ is their elementary coefficient of index
$i$, and expansion along the first row gives the reciprocal series
recursion for the complete homogeneous functions.
For $q=32$ its value at all ones is
$\binom{t+c}{c+1}=969$ or $495$, both odd. Reduction of the cyclotomic
ring at $2$ sending the primitive root to $1$ proves nonvanishing
in characteristic zero. Each of the sixteen complex conjugates has
absolute value bounded by that count. The sixteenth power is below
the respective prime bound, so no reduction to the stated fields
can vanish. Indeed a vanishing reduction forces the integer product
of all conjugates to be divisible by $p$.

For half rate choose the pairs beginning at $i=1,3,5,7,9,11$.
For the first four use the minors
$D_j=e_j^2-e_{j-1}e_{j+1}$ at $j=2,4,6,8$.
For the last two use $D_{11},D_{13}$, which are $e_t^2$ times
$D_6,D_4$ on the inverse set. For quarter rate take three columns
starting at $1$. For the last two rates use pairs starting at $1,4$.
The second pair reverses to a pair beginning at $2$ for the inverse
set since $e_i(S)=e_t(S)e_{t-i}(S^{-1})$ in root notation.

## Counting exceptions before conditioning

Sample a uniform $t$-subset of all $q$ roots. Inversion preserves
this distribution. We bound the probability $\epsilon_0$ of failing
the sufficient minor tests.

For $t=9$, consider a window matrix with $a+1$ rows, initially
$a$ consecutive columns starting at $i$, aiming for rank $a$.
Adjoining the last sampled root $x$ replaces each elementary
coefficient by $e_j+x e_{j-1}$ in terms of the preceding sample.
Thus the predecessor has an extra column, starts one index earlier
and is multiplied on the right by a matrix with columns
$x\mathbf e_j+\mathbf e_{j+1}$ in standard basis notation. Its image
has codimension one. If the predecessor has rank $a+1$ the result
has rank at least $a$. At rank $a$ the predecessor has nonzero
kernel. The image hyperplanes have normals $(1,-x,(-x)^2,\ldots)$,
so generically they omit a fixed nonzero kernel vector. Some order-$a$
minor is therefore a nonzero polynomial of degree at most $a$ in $x$.
At most $a$ available values cause a drop. This reasoning applies
also on continuing the recursion with more columns.

At predecessor depth $l\ge1$ the first $a+1$ columns give a square
Hankel determinant of degree $(a+1)(i-l+a)$ when $i-l\ge -a$.
It is nonzero as a polynomial. The antidiagonal contributes the
unique monomial with the first $i-l+a$ variables each to power $a+1$
and no others, up to sign. Indeed every factor must use exactly those
variables. The index is within the $9-l$ available variables in the
tests. A nonzero polynomial of degree $D'$ on $s'$ distinct samples
has zero probability at most $D'/(q-s'+1)$ by induction on variables,
bounding zeros in the last variable after testing its leading
coefficient. At depth $i+1$ the start $-1$ already forces rank at
least two. More generally at start $1-a$ a triangular minor forces
rank at least $a$. Thus sum the drop costs through depth $i+a-1$,
bounding the probability of predecessor rank $a$ by the square
determinant failure there. Each denominator product is at least
$(q-8)(q-7)$. This gives
$$
 \epsilon_0\le
 \begin{cases}
  3(12+8)/((q-8)(q-7)) & q=32,\ d=8,\\
  2(6+3+9+6+3)/((q-8)(q-7))+3/(q-8) & q=64,128 .
 \end{cases}
$$
Here $(a,i)=(3,1)$ gives the first row and $(2,1),(2,2)$ the second.
The last term allows failure of the degree-three end determinant.

For half rate, translation of exponents preserves the minor tests by
homogeneity. Since $17$ is a unit modulo $32$, take the unique sum-zero
representative in each orbit. With primitive root $28$ modulo $97$,
exactly $16,959,808$ of $17,678,835$ representatives have nonzero
$D_2,D_4,D_6,D_8$ there. This proves nonvanishing of the corresponding
cyclotomic integers, hence also of their inversions in characteristic
zero. The verifier splits the exponents at 16, pairs subsets by size
and opposite sum, and convolves their elementary coefficients modulo
97. Each integer dot product is at most $10\cdot96^2$.

We still have to allow the cyclotomic integers to vanish in the
target field. If any reduction of a nonzero $D_j$ vanishes then the
absolute norm is at least $p>2^{240}$, so the mean absolute value
over its sixteen complex conjugates exceeds $2^{15}$. This includes
the inverse orientation. For $E_j=\mathbb E |e_j|^2$ in complex
numbers, put $a_0=1$ and compute
$$
 a_j=-\sum_{i<j}a_i\binom{32-2i}{j-i},\qquad
 E_j=\sum_{i=0}^j a_i\binom{32-2i}{j-i}
                 \frac{\binom{17}{j+i}}{\binom{32}{j+i}}.
$$
Indeed $a_i$ sums the ratios of products on ordered disjoint
$i$-sets of the full group. In the squared elementary function,
removing a common intersection of size $j-i$ leaves such a pair.
On the full group the square vanishes for $1\le j\le9$, giving the
recursion. On a random subset the fraction measures inclusion of the
union. Every conjugate has this same expectation under sampling.
Using $2|ab|\le |a|^2+|b|^2$, Markov and a union bound give
$$
 \epsilon_0\le 1-\frac{16959808}{17678835}
 +2^{-15}\sum_{j=2,4,6,8}
 \left(E_j+\frac{E_{j-1}+E_{j+1}}2\right).
$$

## Balancing the phase and the continuation

Let $P_z$ count $t$-sets avoiding exponent zero with sum $z$ and
$\eta=qP_1/\binom qt$. Every translation orbit has a unique sum-one
member since $t$ is odd. All the sufficient rank conditions are
invariant under translation, so the exceptional probability under
the uniform phase-one distribution is at most $\epsilon_0/\eta$.

Reweight this distribution as in
[balancing the locator distribution](moving-conormals.md#balancing-the-locator-distribution).
Let $G$ be the Gram matrix of the incidence rows indexed by nonzero
exponents. Its entries count phase-one sets containing the given
root or pair. The verifier counts subsets by size and sum with
descending size updates. To require a root $i$, subtract counts
containing it from the unrestricted counts at one smaller size and
sum shifted by $-i$, iterating to size zero. Apply the same recurrence
inside this family to require another root.

Write $\alpha_0,\beta_0$ for the midpoints of the diagonal and
off-diagonal ranges and $w_1,w_2$ for their widths. Use
$\delta=\alpha_0-\beta_0$, $C=w_1+(q-2)w_2$ and let $\Pi$ subtract
the coordinate mean. On the zero-sum space $\Pi G$ differs from
$\delta I$ by infinity norm at most $C$, by centering both intervals
and using $\|\Pi\|_\infty\le2$. The row sums are $tG_{ii}$, giving
the sharper centered right hand side in
$$
 \Pi G z=-\Pi G\mathbf1,\qquad
 \|z\|_\infty\le R=
 \frac{t\max_i|G_{ii}-tP_1/(q-1)|}{\delta-C}.
$$
We check $\delta>C$ and $R<1$, so a zero-sum solution exists by
the geometric series. Normalize the weights $\sum_{i\in S}(1+z_i)$.
First inclusions all equal $u$ and the density relative to uniform
is at most $\rho=(1+R)/(1-R)$. Hence $\epsilon=\rho\epsilon_0/\eta$
bounds the exceptional mass.

For (1), divide a polynomial on the locator coefficients by all
available root-hyperplane factors. Each degree removed costs exactly
$u$ in mean multiplicity. The residual restricts nontrivially on
every first hyperplane and has a common degree bound. Expose the
first root uniformly in the set. Under uniform phase-one sampling,
the [flag estimate](moving-secants.md#the-half-rate-flag-estimate)
bounds the mean residual multiplicity by that degree times the
expected maximum conditional inclusion probability on the remaining
layers $b=t-1,\ldots,2$. Restriction only raises multiplicity, and
division of the locator by the exposed linear factor identifies the
next coefficient space. Passing back to the balanced distribution
costs at most $\rho$ **once** on the nonnegative residual multiplicity.

Here are the precise substitutions for the uniform continuation bound.
Use baseline $c_0=0.5334$ for half and $(t-1)/(q-2)+0.001$ otherwise.
In the linked variance calculation replace $32,14,17$ by $q,q-1-t,t$
and start at $b=t-1$. At size $s=q-1-t+b$, for $b=2$ include every
possible number $i\ge1$ of complete pairs with factor $(1-c_0 i)_+$.
For each fixed-point count $f=0,2$ there are $q/2$ sums with
$w=(q-f)/2$ pairs and
$$
 \sum_j\binom fj\binom wi\binom{w-i}{s-2i-j}2^{s-2i-j}
$$
available sets with exactly $i$ pairs, using feasible indices only.
Divide the summed weighted counts by $\binom qs\binom s2$.
The variance bounds for $b\ge3$ use the same uniform translation
and equal-sum count as in the linked proof. Divide the total positive
excess by $\sum_{z\ {\rm odd}}P_z/\sum_z P_z$ before adding the
baseline, since odd-unit multiplication identifies all odd-phase
flag costs. Call the resulting bound $U$. In every row $\rho U<u$,
which proves (1).

## Combining the inequalities

Put $\alpha=Jh/((J+1)h+r)$, $e_0=m(1-1/J)\ell$. The following
bounds are in millionths, rounded up except for the last column
which is rounded down.

| Rate | $\rho$ | $\rho U$ | $\epsilon$ | $1-(1-u)/\alpha$ |
|---|---:|---:|---:|---:|
| 1/2 | 1001560 | 548044 | 333804 | 404691 |
| 1/4 | 1004439 | 269114 | 139739 | 222734 |
| 1/8 | 1000171 | 130056 | 82038 | 83056 |
| 1/16 | 1000009 | 64493 | 30892 | 41211 |

The largest integer cutoff satisfying $(\ell-uv)/(1-u)\ge e_0/m$
is, with $a=1+(J-1)u$,
$$
 \lambda=\left\lfloor
 \frac{a B(D-r)}{a(D-r)+Ju(2h+r)}
 \right\rfloor .
$$
Thus (1) forces $e>e_0$. On good locators (3) gives
$j_S>m\ell+\alpha(e-e_0)$. On exceptions use $j_S>m\ell$.
The mean therefore exceeds $m\ell+(1-\epsilon)\alpha(e-e_0)$.
This contradicts (1), whose upper bound at $e_0$ is at most $m\ell$
and has slope $1-u<(1-\epsilon)\alpha$. Lower orders embed by
ignoring the extra slots.

At half rate [coefficient extraction](normal-frame.md#combining-the-bounds)
forces total degree in slots $Y_{53},\ldots,Y_s$ strictly above
$(\lambda-A)m/(\lambda-D+s)$ for every nonzero interpolant at target
$A$. For the [two positive profiles](discounted-jets.md) this gives
at least $316,306,540,569$ at $s=524,200,000$, $m=1,790,800,000,000,000$
and $320,226,072,665$ at $s=529,000,000$, $m=1,829,200,000,000,000$.

Run with NumPy and assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/varying_secants.py
