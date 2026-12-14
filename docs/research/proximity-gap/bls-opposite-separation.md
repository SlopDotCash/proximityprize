# Opposite values in the BLS scalar field

In the [half-rate pole construction](pole-palette.md), the best
additional gain at the BLS scalar prime is **131 agreements**, even
when different formal labels can share sites if their field values
coincide. This also allows arbitrary use of the one remaining point
over the pole. Fix size 130, path sums seven, a single joint class
and the ordinary received values of that construction. Within these
restrictions the optimal failure certificate is
$125\cdot2^{22}+1-131=524287870$ errors. The unrestricted first
failure remains open.

The separation argument applies to any prescribed path sums. It
uses an [integer certificate](../../../scripts/probes/bls_opposite_units.json)
checked by the [probe](../../../scripts/probes/probe_bls_opposite_separation.py).
The arguments connecting it to the field values and the population
are written proofs.

## Which units must collide?

Let $\zeta$ have order 256 and let $T$ be a set of exponents excluding
$0,128$ modulo 256. Write $L_T(Y)=\prod_{a\in T}(Y-\zeta^a)$.
For $1\le a\le127$ put $x_a=|T\cap\{a,-a\}|$. The tree has root
64 and children $b,128-b$ at each even node $2b$. The profile
specifies the sum of occupancies on each root-to-leaf path.
Write $d_b=x_b-x_{128-b}$ for $1\le b\le63$, indexing by the first
child instead of the parent. Define
$$
 c_a=\frac{1+\zeta^a}{1-\zeta^a}.
$$
Since $c_{-a}=-c_a$, $c_{128-a}=-1/c_a$ and $c_{64}=\zeta^{64}$,
$$
 \frac{L_T(-1)}{L_T(1)}=\pm c_{64}^{x_{64}}\prod_{b=1}^{63}c_b^{d_b}.
$$
Thus equal ratios for $T,T'$ imply
$\prod_b(c_b^4)^{\delta_b}=1$, with $\delta=d(T)-d(T')$ and
$|\delta_b|\le4$. The same conclusion holds for opposite ratios
differing by a sign.

Under a common profile $\delta_b=0$ for odd $b$, since sibling
leaves have the same ancestors. This leaves just 31 coordinates
$v_j=\delta_{2j}$, corresponding to the fourth powers of
$C_j=(1+z^j)/(1-z^j)$ with $z=\zeta^2$. For either order 256 or
128, changing the primitive root multiplies indices by an odd unit.
After identifying opposite indices and translates by half the order,
the nonexceptional representatives are permuted and some fourth powers
inverted. Indeed the omitted classes are the multiples of a quarter
of the order. Signed permutations preserve the box and both norms
used below.

## Certifying the BLS lattices

Use the BLS12-381 scalar prime
$$
 p=52435875175126190479447740508185965837690552500527637822603658699938581184513
$$
and $\zeta=7^{(p-1)/256}$. The certificate provides rows of
exponents $a_m$ for the pairwise coprime prime powers
$$
 m=2^{32},3,11,19,10177,125527,859267,906349^2,52437899,254760293^2.
$$
The probe checks the bases $q$ of these powers by trial division,
$m\mid p-1$, $7^{p-1}=1\bmod p$ and
$\gcd(7^{(p-1)/q}-1,p)=1$. At every prime divisor of $p$ the order of
7 must therefore be divisible by the product of the displayed powers.
That product exceeds $\sqrt p$, proving primality. The root is checked
by its 128th power. For each $m$ the probe verifies that
$g_m=7^{(p-1)/m}$ has order $m$ and checks all 63 identities
$$
 (c_j^4)^{(p-1)/m}=g_m^{a_{m,j}}.
$$

In dimension 63 take the full rows and in dimension 31 take the even
columns. Every field relation lies in the lattice of vectors $v$
satisfying $a_m\cdot v=0\bmod m$ for all $m$. In both dimensions
the index is
$$
 I=\prod_m\frac{m}{\gcd(m,a_{m,1},\ldots,a_{m,n})}
 =2066103864267099934576922052815691673739965068858630681252593664,
$$
where the indices in the formula refer to the retained columns.
The factors are the image orders for individual rows. The Chinese
remainder theorem on each coordinate makes the images independent.

The supplied integer basis rows $b_i$ satisfy every congruence.
Their Gram determinant is $I^2$, so they span the entire lattice.
The following check uses only integers. Start with the Gram matrix,
set $D_{-1}=1$, and at step $i$ keep $D_i=A_{ii}$ and the rest
of row $i$. Replace each trailing entry by
$$
 A_{jk}\gets(D_i A_{jk}-A_{ji}A_{ik})/D_{i-1}.
$$
All divisions are checked. By the orthogonal projection formula,
at the start of this step the trailing matrix is $D_{i-1}$ times
the Gram matrix after projection off the preceding rows. Hence
$D_i/D_{i-1}$ is the squared Gram–Schmidt length and the final
$D_i$ is the Gram determinant. No quality guarantee for a lattice
reduction algorithm enters the proof.

In dimension 31 the least floor of these ratios is **4009**.
Projecting a nonzero integer combination off the rows preceding
its last nonzero coefficient gives squared norm at least 4009.
The collision box has squared norm at most $31\cdot16=496$.
Thus within any one profile, equal ratios force equal $d$ at BLS.

In dimension 63 the least floor is nine. Here the probe enumerates
all combinations of squared norm at most 80. In descending order
of $i$, fix later coefficients $x_j$ and write
$s=\sum_{j>i}A_{ij}x_j$ with the saved row. The squared contribution
along the $i$-th Gram–Schmidt direction is
$$
 \frac{(D_i x_i+s)^2}{D_iD_{i-1}} .
$$
Starting with $R=4096\cdot80$, choose every integer $x_i$ with
$|D_i x_i+s|\le\lfloor\sqrt{R D_iD_{i-1}/4096}\rfloor$. Subtract
the floor of 4096 times the contribution from $R$. Rounding leaves an
upper bound on the remaining allowance, so no eligible vector is lost.
The search visits 1,148,589 nodes and only the zero vector reaches the
end. Thus distinct $d$ with $\|\delta\|_2^2\le80$ are separated even
across profiles. This includes any two vectors of individual
$\ell^1$ cost at most ten since $\|\delta\|_\infty\le4$.

## A uniform short-distance bound

At any sponsor prime, take equal-size supports in the same profile
with equal ratios. We show $\|v\|_1\le12$ forces $v=0$.
In characteristic zero let $z$ now be a primitive 128th root and
$i=z^{32}$. The field $K=\mathbb Q(z+z^{-1})$ has
degree 32 over $\mathbb Q$. The numbers $u_j=iC_j$ are units in $K$. Indeed conjugation negates both factors.
For $z^j$ of order $M\ge8$, the odd exponent $1+M/2$ takes it to
$-z^j$. The quotient $(1+z^j)/(1-z^j)$ is therefore a geometric
sum and its inverse is one as well by exchanging $z^j$ and $-z^j$.
Reduction at $z=\zeta^2$ is defined since all denominators are units
at the sponsor prime.

Modulo that prime, $U=\prod_j u_j^{v_j}$ must be $1$ or $-1$.
Indeed $x_{64}+\sum_b d_b\equiv|T|\pmod2$, so after replacing
$C_j$ by $u_j/i$ the remaining power of $i$ is even in the ratio
comparison. For nonzero $v$ in the box, $U\ne\pm1$ in characteristic
zero, since reduction at BLS followed by fourth powers would
contradict the 31-dimensional certificate. Thus one of the nonzero
integer norms $N_{K/\mathbb Q}(1\pm U)$ is divisible by the prime.

Both absolute norms are bounded above by
$$
 \prod_{\substack{1\le a<64\\a\ {\rm odd}}}
 \left(1+\prod_{j=1}^{31}|\cot(\pi aj/128)|^{v_j}\right).
$$
Its logarithm is convex, a sum of terms $\log(1+\exp(L(v)))$
with $L$ linear. On $|v_j|\le4,\sum |v_j|\le12$ it suffices to check the
vectors with exactly three entries $\pm4$ and all others zero.
Indeed in one orthant scale magnitudes by four. Two fractional entries
permit an opposite perturbation, and a single fractional entry cannot
saturate the integral sum bound. Vertices with fewer than three
nonzeros are averages of signed completions.

The probe tests all $8\binom{31}{3}=35960$ choices. For each cosine
$\cos(2\pi j/128)$ it uses reflection and the positive half-angle
square root with outward rounding on the $2^{-64}$ grid. For upper
endpoint $c$ it rounds $((1+c)/(1-c))^2$ upwards on the $2^{-24}$
grid, bounding the fourth power of the cotangent. Negative exponents
use the complementary angle. Every product is below $2^{225}$,
contradicting divisibility by a sponsor prime. This includes all
pairs of vectors of individual cost at most six in a common profile.

## Counting the last pole point as well

Return to BLS and the [size-130 construction](pole-palette.md#a-single-centre).
Fix path sums seven and a joint class $(L_T(0),L_T(1))$. With
$h=2^{22}$ there are $131h-1$ ordinary and common hits. Keep the
prescribed centre on the ordinary fibres, but allow arbitrary values
on both exceptional fibres. The $h-1$ roots of the multiplier over
one may all be served for free. On the opposite fibre the multiplier
is nonzero, so a site serves only one value of $L_T(-1)$. By
separation this fixes $d$ and the value itself specifies one of
at most two signs. The [signed label bound](pole-palette.md#can-choosing-the-signs-separately-improve-the-gain)
therefore applies directly to physical values.

For a gain of 132, each retained label needs at least 131 opposite
sites. A label served at exactly 131 needs the last point over one
for every retained message of that label. Since the multiplier is
nonzero there, evaluation of $(R-L_T)/(Y(Y-1))$ at one fixes
$L_T'(1)$, with $R$ the common reference locator.

Fix an occupancy pattern with $s$ singleton nodes. In the notation of
the signed label proof, a flip of representative $a$ contributes
$(128-a,1)$ in $\mathbb Z/256\times\mathbb Z/2$ to the two value
constraints. The Fourier estimate there, with absolute error in
both directions, gives $2^s/512\pm2^{64}$ orientations per prescribed
sum for **any subset** of the singleton indices.

For $s\ge24$, two distinct unordered pairs have the same integer
sum since $\binom{24}2>253-3+1$. They are disjoint. Write
$a+b=c+d$ for their indices. Flipping either pair alone among
these four gives the same group sum. Yet the change in
$L_T'(1)/L_T(1)$ under a flip of $a$ is $-c_a$, and
$$
 c_a+c_b=\frac{2(1-\zeta^{a+b})}{(1-\zeta^a)(1-\zeta^b)}
 \ne c_c+c_d .
$$
The numerator is nonzero. Equal denominators would give equal
sums and products of the two field roots, forcing identical pairs.
Hence for each completion of the other flips to the required group
sum at least one of these two orientations is forbidden. There
are at least $2^{s-4}/512-2^{64}$ such completions. Subtraction
bounds the pole-dependent population by
$(15/16)2^s/512+2\cdot2^{64}$, also valid trivially for $s<24$.

Combine this last bound with weight $16/132$ and the original
Fourier bound with weight $116/132$. For a label with vector
population $w$ the resulting upper bound is
$$
 \lambda\,w/512+(148/132)A_0\,2^{64},\qquad
 A_0=159868837758,
$$
where $\lambda=131/132$ for 131 sites and $\lambda=1$ for at
least 132 sites. Here $A_0$ bounds the number of occupancy patterns
per vector. Thus $\sum\lambda\le h/132$ and there are at most
$\lfloor h/131\rfloor$ labels.

From the [palette and tail calculations](pole-palette.md#can-choosing-the-signs-separately-improve-the-gain),
the top $K=15981$ vector populations sum to
$N=39450243506692381201180188937362166646904$, with each exceeding
$w_0=372530555104058235897641154300542976$. Duplicate each
population to allow two signs. Moving fractional weights to the
largest entries bounds the total number of served messages by
$$
 \left\lfloor
 \frac{2N-(2K-h/132)w_0}{512}
 +\lfloor h/131\rfloor\frac{148}{132}A_0\,2^{64}
 \right\rfloor
 =154072339674379534521452940825949459208
 <\lfloor p/2^{128}\rfloor .
$$
The existing construction attains gain 131. This establishes the
claimed optimum within the stated restrictions. Pooling different profiles
with equal $d$ remains a separate question.

## Reproduction

Run with assertions enabled. The first two probes supply the
population inputs. The last uses only the standard library and
the supplied certificate, including the independent index and
Gram checks.

~~~sh
python3 -B scripts/probes/sponsor_ceilings/pole_palette.py
python3 -B scripts/probes/sponsor_ceilings/pole_palette_tail.py
python3 -B scripts/probes/probe_bls_opposite_separation.py
~~~
