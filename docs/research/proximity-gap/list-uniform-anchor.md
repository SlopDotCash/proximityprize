# The cost of agreeing at a split prime

## Why look at the whole list?

One more physical hit in the reserved-fibre construction prescribes the
value of a product of chords. Over the complex numbers there is a
particularly nice way of describing all the products with one value.
At a split prime some of these products can coalesce. At BLS we could
[rule out short new relations](list-bls-chords.md) by an explicit
lattice calculation. The [average over primes](list-anchor-energy.md)
put a limit on the exceptional set. Both approaches leave open the
possibility of an exceptional prime with a very large list.

There is another quantity to measure. Lift the products back to the
complex numbers and ask how **far apart** they must be if they become
equal modulo a large prime. Their differences have enormous norm.
One difference can afford this. A large collection must pay the cost
for every pair at once. Real signs matter here. A pair of opposite
signs can have a large difference even if the magnitudes are close.
Three nonzero real numbers cannot all have opposite signs in pairs.
A positive semidefinite kernel accounts for the same obstruction in
a list of arbitrary size.

A second issue is the size of the products. A list may concentrate on
unusually large chords. We first expose some of the selected roots,
then predict the log magnitudes of those left over from the ones we
saw. The right amount of shrinkage makes the prediction error
independent of the unknown squared mean. This combination of the
norm, signs and partial observation is the proposed new step relative
to the two previous approaches in this repository. It does not
require a claim of historical priority.

## Theorem

Let $p$ be **any** prime at least the BLS12-381 scalar prime with
$256\mid p-1$. Let $U_t(p)$ be the maximum number of $t$-subsets $T$
of $\mu_{256}\setminus\{1\}$ with a prescribed product and prescribed
value $L_T(1)$, where $L_T(Z)=\prod_{a\in T}(Z-a)$. Then

$$
 U_{32}\le498754188099841970138760754,\qquad
 U_{33}\le2748060743418748785683452687. \tag{1}
$$

For the production parameters $n=256h=2^{30}$, $k=32h$, on any
smooth coset and at any positive interleaving width, normalize the
coset to the group and write $Y=X^h$. Fix one arbitrary received
word $W$ and one reference
$$
 W_0=g(X)+H(X)Y^{32}+G(X)/Y,
 \qquad \deg g<k,\quad \deg H,\deg G<h.
$$
The coefficients may be vectors. Count messages with at least $34h$
hits against $W$ that have at most $h/2$ misses against $W_0$ on
some 33 fibres of $Y$. Each message may choose different fibres and
different misses. Their number is at most

$$
 139511681827881913154716894375148781568
 < 0.906 \left\lfloor p_{\rm BLS}/2^{128}\right\rfloor . \tag{2}
$$

In particular, throughout the prize prime range the first error count
giving an over-budget list **within the ordinary reserved-fibre family**
is exactly $931135489$. The [construction](list-bls-chords.md#attainment-at-eighth-rate)
at $34h-1$ hits uses more than $2^{128}$ messages, enough for every
$p<2^{256}$. This does not imply a lower bound on the unrestricted
first failure. It is still possible for a large list to avoid the
concentration condition altogether.

## 1. The norm forces separation

Fix a generator of the 256th roots in the field, and lift it to
$\zeta=\exp(2\pi i/256)$. Identify sets with exponent sets. In one
family first fix the selected exponents divisible by 16. There are
15 available. Cancel their factors. There remain $N$ selected
exponents among 240. Choose a core of $c=N-r$ of those selected
exponents, and write $D$ for the $r$ remaining exponents. Conditional
on the core, the products
$$
 a_D=\prod_{i\in D}(1-\zeta^i)
$$
are congruent at the chosen prime above $p$. Also $\sum_{i\in D} i$
is fixed modulo 256 since the product of the corresponding field
roots is fixed. Thus $a_D/\overline{a_D}=(-1)^r\zeta^{\sum i}$ is
constant. The congruence holds at the conjugate prime as well. In
each complex embedding, all the $a_D$ lie on a line through zero.

Take the 64 embeddings $u=1,3,\ldots,127$, one in each conjugate pair.
Use natural logarithms. Set
$$
 x_i(u)=\log|1-\zeta^{ui}|,\qquad
 X_D=\sum_{i\in D} x_i,\qquad
 \mu_D=\mathbb E_u X_D(u)=\frac{\log 2}{128}
        \sum_{i\in D}2^{v_2(i)} .
$$
Indeed the norm of $1-\zeta^i$ is $2^{2^{v_2(i)}}$, by evaluating
the corresponding dyadic cyclotomic polynomial at one, with each
primitive conjugate repeated $2^{v_2(i)}$ times. The prime above 2 is
unique and has norm 2. For example $\Phi_{256}(Z)=Z^{128}+1$
reduces to $(Z+1)^{128}$ modulo 2 in the cyclotomic integer ring.

If $a_D\ne a_E$, the absolute norm of their difference is divisible
by $p^2$ and by the smaller of their two powers of 2. The two primes
above $p$ are distinct since the generator has order 256. Taking
logs gives
$$
 \mathbb E_u\log|\sigma_u(a_D-a_E)|\ \ge\
 P+\min(\mu_D,\mu_E),\qquad P=\log(p)/64>2.76 . \tag{3}
$$
Here $\sigma_u(\zeta)=\zeta^u$. In particular the ordinary mean
logarithmic height of the products almost cancels from the comparison.

## 2. A polynomial price for signs and exact collisions

Take a uniform member of the remaining family and a uniform core in
it. Given the core, the completion $D$ is uniform among all compatible
members. Draw $E$ independently from this conditional law. Let
$\theta=\Pr(a_D=a_E)$ including coincidences of the sets themselves.
It is averaged over cores with their actual probabilities.

At one embedding and core, write $X=X_D(u)$, $X'=X_E(u)$ and use the
signs $s_D,s_E$ along the common line. Put
$$
 z=s_Ds_E\exp(-|X-X'|).
$$
For unequal products the log difference equals
$\max(X,X')+\log(1-z)$. The useful upper bound, valid for $-1\le z<1$,
is obtained from the first five terms of $-\log(1-(1+z)/2)$,
$$
 \log(1-z)\le \log 2-\frac{661}{960}-L(z),\qquad
 L(z)=\frac{31}{32}z+\frac{13}{32}z^2+\frac16z^3+
       \frac3{64}z^4+\frac1{160}z^5 .
$$
All coefficients of $L$ are positive. For any integer $b\ge1$,
the conditional mean of $z^b$ is nonnegative. Indeed for
$v_D=\exp(X)>0$ the kernel is
$$
 z^b=(s_D/v_D)^b(s_E/v_E)^b\min(v_D^{2b},v_E^{2b}).
$$
The minimum is the integral over $t\ge0$ of the product of the two
indicators $[v_D^{2b}\ge t]$ and $[v_E^{2b}\ge t]$. Each integrand
after including the prefactors has expectation a square. Exact
coincidences have $z=1$, with $L(1)=1531/960$.

Subtract the minimum in (3) from the maximum term, averaging over
embeddings. This leaves
$\tfrac12\mathbb E_u |X-X'|+\tfrac12|\mu_D-\mu_E|$.
It vanishes on exact coincidences. Including all ordered pairs in the
polynomial estimate and removing coincidences therefore gives
$$
 (1-\theta)P\le
 \sqrt{V/3}+\sqrt{V_\mu/3}+\log2-\frac{661}{960}
 +\frac{1531}{960}\theta . \tag{4}
$$
Here $V$ is the conditional variance of $X_D(u)$ averaged over cores
and embeddings and $V_\mu$ the conditional variance of $\mu_D$
averaged over cores. We used the Gini bound
$\mathbb E|Z-Z'|/2\le\sqrt{\operatorname{Var}(Z)/3}$ followed by
Cauchy–Schwarz. To see the bound for a uniform list of $q$ numbers,
sort it. The coefficients of the centred numbers in the half-sum of
ordered differences are $2j-q-1$, $1\le j\le q$. Their squares sum
to $q(q^2-1)/3$. Divide by $q^2$ after applying Cauchy–Schwarz.

## 3. What can a partial set predict?

Use the normalized Euclidean norm on the 64 log coordinates and put
$q=7/1000$. Augment the site vector to
$$
 y_i=\left(\sqrt{1+q}\, x_i,\
 \sqrt{1+1/q}\,(2^{v_2(i)}-1)\log(2)/128\right).
$$
Subtracting the same constant at every site does not change a
conditional variance for fixed size. For valuation weights $1,2,4,8$
the squared norms are respectively below
$0.771528,0.734169,0.699885,0.762824$, by the replay below. This is
why we exposed the 15 higher-valuation sites separately.

Fix any of the remaining $N$-sets. Let $m$ and $A$ be its vector mean
and its mean squared norm. Let $S$ be the sum on the set and $C$ the
sum on a uniformly sampled $c$-core. If $d^2=cr/(N-1)$, then
$\mathbb E C=cm$ and $\mathbb E\|C-cm\|^2=d^2(A-\|m\|^2)$.
Expand the square using single and pair inclusion probabilities
$c/N$ and $c(c-1)/(N(N-1))$ to obtain this identity.

Predict the completion $S-C$ by $(N/(c+d)-1)C$. Even on this
one fixed set the squared error in expectation is
$$
 \mathbb E\left\|S-\frac{N}{c+d}C\right\|^2
 =\left(1-\frac{c}{c+d}\right)^2 N^2\|m\|^2
  +\frac{N^2 d^2}{(c+d)^2}(A-\|m\|^2)
 =\left(\frac{Nd}{c+d}\right)^2 A .
$$
Now average over the family. Conditional variance is no greater
than the error of any prediction from the core. Weighted
Cauchy–Schwarz gives
$$
 \sqrt{V/3}+\sqrt{V_\mu/3}
 \le\sqrt{\frac{(1+q)V+(1+1/q)V_\mu}{3}}
 \le G_{N,r}:=\frac{N\sqrt{0.7716/3}}{1+\sqrt{c(N-1)/r}}.
$$
Thus (4) forces
$$
 \theta\ \ge\
 \frac{2.76-G_{N,r}-0.693148+661/960}{2.76+1531/960}. \tag{5}
$$

## 4. Counting the exact coincidences

The remaining sites have inverse-pair representatives $1\le j<128$
with $16\nmid j$. Giving each pair its occupancy $0,1,2$ gives
eight binary trees of four levels with eight leaves each. A parent
is obtained by doubling the child index modulo 256 up to sign.
Equal complex products $a_D$ have equal path sums from root to
leaf. Indeed on squaring the modulus one uses
$U_j=(1-\zeta^j)(1-\zeta^{-j})$, $U_{2j}=U_j U_{128-j}$ and the
independence of the 64 odd chords. Here is a short independent
certificate for this last step. In any multiplicative relation
$\prod U_j^{b_j}=1$ on the odd representatives, apply every odd
powering up to sign and reduce $\zeta$ to 5332 modulo the prime
15361. This element has order 256. Take logs to base 7 modulo
three. The resulting matrix
$$
 [\log_7(2-5332^{ij}-5332^{-ij})\bmod 3]_{i,j=1,3,\ldots,127}
$$
has rank 64 by elimination in the replay. All $b_j$ are multiples
of three. Since the original complex chords are positive, dividing
the exponents by three gives another relation. Iteration forces
all of them to vanish. This supplies a finite alternative to the
[general independence lemma](list-anchor-energy.md#2-the-contribution-already-present-in-characteristic-zero).

For fixed occupancies, changing a singleton from the negative to the
positive representative multiplies the product by $-\zeta^j$.
Fourier inversion on the 256 possible phases and the triangle
inequality bound each frequency $f$ by a sum of nonnegative weights.
If the required ratio is outside the group of phases the actual
count is zero. At that frequency mark size by a positive variable
$z_f$. Use weights $1,2z_f|\cos(\pi f(128+j)/256)|,z_f^2$ at each
node. The size-$r$ contribution is bounded above by the total
weighted sum times $z_f^{-r}$.

For each odd leaf $j<128$, start at $F(v)=[v=0]$. For
$l=0,1,2,3$ replace this function simultaneously at all $v$ by
$$
 F(v)^2+2z_f|\cos(\pi f(128+2^l j)/256)| F(v-1)^2
 +z_f^2 F(v-2)^2.
$$
Write $M_j(f)$ for the final maximum over $v$. By the
[tree Hölder inequality](list-bls-chords.md#4-how-many-selectors-can-one-extra-symbol-serve)
the total at frequency $f$ is at most
$(\prod_j M_j(f))^{1/8}$. Briefly, prescribe the target on each
leaf. On each subtree bound the sum by the geometric mean of the
regular trees obtained by copying each leaf's weights and target.
Condition on the root occupancy first. The two child bounds combine
by squaring their regular contributions inside the geometric mean.
Hölder then sums over the root choices. Finally each tree has eight
leaves, giving the stated exponent.

We can choose a different $z_f$ at every frequency because each
one bounds its own nonnegative size coefficient. Odd multiplication
permutes the leaf paths up to signs, so the product of maxima depends
only on the frequency's 2-adic valuation. The replay gives the following
upper bounds $K_r$ for the number of $r$-subsets yielding a prescribed
exact complex product, after summing over frequencies and dividing
by 256.

| $r$ | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|
| $K_r$ | 23015364 | 76324096 | 258030704 | 895282419 | 3228277922 |

If the fixed-intersection family has $M>0$ sets, a core with $b$
completions has probability $b/(M\binom Nr)$ and conditional
collision probability at most $K_r/b$. Hence
$$
 \theta\le\frac{\binom{240}c K_r}{M\binom Nr}.
$$
For $N=17$ through 33 use the choices below. The bounds in (5)
are positive throughout.

| $N$ | 17–19 | 20–22 | 23–25 | 26–29 | 30–33 |
|---|---:|---:|---:|---:|---:|
| $r$ | 13 | 14 | 15 | 16 | 17 |

Sum the resulting bounds on $M$ with multiplicity $\binom{15}{t-N}$
for $t-15\le N\le t$. This proves (1).

## 5. The denominator saves a root

Apply [the common rational reconstruction](list-bls-chords.md#5-recovering-the-common-rational-function)
to the 33 labels chosen for each message. Within each fixed constant
term $c=L_T(0)$ it gives a common reduced vector fraction with
$$
 Y(W_0-f)=L_T(Y)B_0(X)/D_0(X),\qquad \deg B_0<h+\deg D_0.
$$
Every $D_0$ divides every $L_T(Y)$ in its class. The reconstruction
used only high and low coefficient comparison, so applies to every
prime under consideration. If $B_0=0$ there is only one message
in that class.

When $D_0=1$, high coefficients give $B_0=H$ and low ones give
$cH=G$. Thus there is at most **one** such class with nonzero
numerator. It costs at most $nU_{33}$. Indeed at most $34h-1$
sites are explained by the selected labels and numerator zeros.
At any other hit, evaluation determines a nonzero $L_T(y)$ at
$y=x^h$, and scaling labels by $y^{-1}$ reduces to (1).

When $D_0\ne1$, exempt the $33h-\deg D_0$ selected sites outside
its roots and all numerator zeros, again at most $34h-1$ sites.
At each remaining hit there are two possibilities.

* If $D_0(x)=0$, cancel the simple site root. Every selector contains
  $y$, and evaluation determines $L_{T\setminus\{y\}}(y)$ from the
  nonzero vector $B_0(x)h x^{h-1}/D_0'(x)$.
* Otherwise $y\notin T$ and $L_T(y)$ is determined and nonzero.
  Pick any root of $D_0$ and let its label be $a$. Every selector
  contains $a$. Divide by $y-a$ to determine
  $L_{T\setminus\{a\}}(y)$.

Both cases have a fixed product on the 32 remaining labels. Thus
this class costs at most $nU_{32}$. For a fixed selector and class
the displayed identity determines the message. Summing over the
256 possible constant terms proves (2), using the larger numerical
bound in (1) once and the smaller one 255 times.

## Verification boundary

Run the [arithmetic certificate](../../../scripts/probes/probe_list_uniform_anchor.py)
from the repository root.

~~~sh
python3 scripts/probes/probe_list_uniform_anchor.py
~~~

Cosines use the half-angle recurrence with outward integer square
roots. For the moments the logarithms use binary range reduction
and the first 13 odd powers of the inverse hyperbolic tangent series,
with the geometric remainder. The Fourier recurrence rounds up at
each step and checks the eighth root with an integer power. The
remaining comparisons use rational arithmetic.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListUniformAnchor.lean)
covers the minimum kernel, its signed powers, the polynomial
majorant and its total loss, and the variance cancellation.
The full number-theoretic, sampling and counting argument is a
written proof. No unrestricted prize theorem follows from this
verification.
