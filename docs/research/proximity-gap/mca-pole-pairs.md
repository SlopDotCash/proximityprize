# What a coincidence of two poles would cost

Consider the [punctured quotient](mca-private-subsets.md) on
$G=\mu_{256}\setminus\{\rho\}$ over the BLS scalar field of order $p$,
with message dimension 128 and 132 marked agreements. Put
$$
 B=\lfloor p/2^{128}\rfloor,\qquad L=B-40,\qquad
 \mathcal P=\mu_{512}\cup\{0,\infty\}.
$$
Take a received pair of minimal common degree five. Keep the notation
$D,a,C$ of the [two-copy argument](mca-combined-prefixes.md).
Here $D$ has length five and $C=K[a]$ in its coordinate algebra over
the algebraic closure $K$. Write $s=\dim C$.

**Claim.** If more than $B$ challenges are bad, then $s\le3$ on any
255 distinct grid sites. On the specified punctured grid, if $s=3$,

* at any multiple pole lying in $\mathcal P$ the derivative of $a$ is nonzero,
* distinct poles in $\mathcal P$ with equal $a$-value must be $0,\infty$,
* in that last case at most one of the two poles is multiple.

In particular, if all poles are in $\mathcal P$, then $s\le2$.

The reason to study coincidences is that each one gives an extra
equation on the masks independent of the challenge. If many masks
share that equation, the equation itself must be very special. Two
different tests detect this. On a small set of positions the equation
has to admit an exceptionally short relation. At the two endpoints,
such relations are abundant. There the equation survives one more
derivative, and rotating it gives a second test on the same data.

## 1. What can be read from a sum of masks?

As in the [locator identity](mca-repeated-sums.md), after discarding
at most eleven exceptional labels and restricting to $L$ others, the
degree-123 error locators satisfy
$$
              E_t\,Q(1+ta)=c_t H\pmod D,
$$
with fixed $Q,H$ nowhere vanishing on $D$ and nonzero $c_t$. In
particular no regular mask uses a pole. Equal integer sums of $h$
masks give equal products of their monic locators, hence proportional
products of the factors $1+ta$ in $C$. For $h<s$ the powers through
$a^h$ are independent. Comparison of constant terms and factorization
recover the multiset of parameters, with zero parameters counted by
the deficit of the degree. For $s\ge3$ this is the Sidon property.
Every nonzero signed difference determines its ordered pair.

Two distinct poles $b,c$ at which $a$ has the same value force
$E_t(b)/E_t(c)$ to be constant after choosing fixed local frames.
This is a multiplicative invariant with distinct site weights
$(b-x)/(c-x)$, interpreted homogeneously. At a multiple pole $b$
where $a'=0$, the logarithmic derivative of $E_t$ is fixed, giving
an additive invariant with distinct weights $1/(b-x)$. At infinity
the weights can be taken to be $x$, using the parameter $1/X$ and
changing sign. Inactive sites may be assigned fresh distinct weights
in the same group over $K$.

Unless one of these coincidences or stationary points occurs, $s=5$.
Indeed at a pole of multiplicity $m$ with nonzero derivative the local
minimal polynomial is $(Y-a(b))^m$. Take the least common multiple
over the poles, with exponent one at every simple pole. In particular
$s=4$ supplies an invariant. The argument is insensitive to the choice
of projective coordinates on the challenge line.

## 2. A Fourier bound for an invariant family

This part uses no grid structure. For a binary family $\mathcal F$ of
size $L$ in $n=255$ positions, let $f$ be the Fourier transform of
its uniform distribution on $\mathbb Z^n$, with frequencies on the
torus and normalized Haar measure. In each variable reflect the
frequency independently through zero. After multiplication by
$\exp(-i\sum_j\theta_j/2)$, the average of the reflected transform
(with its correspondingly reflected phase) is
$\prod_j\cos(\theta_j/2)$, since the coordinates are binary.
By convexity the averaged $|f|^{2h}$ dominates the corresponding
product of $2h$-th powers. For $s=5$ take $h=4$. Orthogonality
and uniqueness of four-term sums up to permutation imply
$$
           (70/256)^{255}\le \int |f|^8\le 24/L^4 ,
$$
contrary to the numerical values.

For $s=4$, use the extra invariant. Write its group additively,
with distinct weights $g_j$. All masks have the same cardinality
and the same weighted sum. Take $U$ uniform on signed vectors with
exactly $a_0=25$ nonzero entries, independently $\pm1$. Write
$\nu$ for its law, $h$ for the law of the difference of two independent
copies, and $G_0=h(0)=1/(2^{a_0}\binom n{a_0})$. Define
$$
       P_0=\frac{\binom{2a_0}{a_0}}{4^{a_0}(n+1-a_0)} .
$$
The $h$-mass of shifts preserving both sums is at most $P_0$.
Expose the signs first. Balance of their totals costs the central
binomial probability. Leave one ordered site choice of one copy
unexposed. At most one of the $n+1-a_0$ possible sites has the
required group weight.

The function $|\widehat\nu|^2$ is reflection invariant. Apply the
previous lower bound at $h=2$ (here the exponent index is two) to get
$$
 \int |f|^4|\widehat\nu|^2 \ \ge\
 C_0=(3/8)^n(2/3)^{2a_0}\!
 \sum_{j=0}^{a_0}
 \frac{\binom{a_0}j\binom{n-a_0}{a_0-j}}{\binom n{a_0}}(21/16)^j .
$$
To see the factors, $\widehat\nu$ averages products of cosines over
supports. Integrating $\cos^4(\theta/2)$ times $1,\cos\theta,\cos^2\theta$
gives $3/8,1/4,7/32$, respectively. The overlap of two supports is
hypergeometric.

Multiply the integral by $L^4$ and expand it as
$\sum_{w\in\mathcal F}\sum_u r(u)h(u-w)$, where $r(u)$ counts ordered
representations $x+y-z=u$. Outside $\mathcal F$ there are at most
two. Indeed, compare two representations by moving the negative
terms to the other side and use uniqueness of three-term sums. A
cancellation within a representation would put $u$ in the family.
Thus this part costs at most $2LP_0$. Within the family $r(u)=2L-1$
by Sidon. Nonzero differences occur at most once, so the remaining
part costs at most $(2L-1)(LG_0+P_0)$. Consequently
$$
       C_0 L^3\le4P_0+2G_0 L .
$$
The [integer and rational checks](../../../scripts/probes/probe_mca_two_moments.py)
give $C_0 L^3>5P_0+2G_0 L$. This rules out $s=4$ even for poles
over an extension field.

## 3. Every small window must contain a relation

Extend each mask by a zero at the puncture. Prescribe **any** 51
positions in the 256-site grid. Divide the remaining 205 into a
prefix of length 125 and a suffix of length 80. Write $m_j$ for
the multiplicities of the binary prefixes. There are at least
$$
         \sum_j m_j^2-L\ \ge\ L^2/2^{125}-L\ >\ 3^{80}
$$
ordered distinct pairs agreeing on the prefix. Two pairs have the
same ternary difference on the suffix. Their full differences are
distinct by Sidon. Subtracting gives a nonzero integral vector $v$
on the prescribed positions such that
$$
 \sum v_j=0,\qquad |v_j|\le2,\qquad
 \sum v_j^2\le204,\qquad \sum v_j g_j=0
$$
for **every** common additive invariant, with the product
interpretation for a multiplicative invariant. In particular the
rational function with divisor $\sum v_j[x_j]$ restricts to a unit
of $C$ up to scale. This follows from the locator identity applied
to the four labels.

The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/McaPolePairs.lean)
takes arbitrary prefix and suffix alphabets of the given sizes.
Its invariant hypothesis says that on prefix collisions the difference
of the retained invariant values is determined by the suffix difference.
This follows by subtracting the constant total and cancelling the
equal prefixes. The invariant can include cardinality as a component.

### Checking the pole pairs

Let $z=7^{(p-1)/512}$, of order 512. The
[finite-field verifier](../../../scripts/probes/probe_mca_pole_pairs.py)
uses $x=z^j$ with $j$ even. Rescaling by a grid point and inversion
permute the full grid. The puncture is allowed to move. Under a
projectivity the locator ratio of two equal-size masks changes only
by a scalar after reparametrization, so equal-value and stationary
conditions on the ratios survive. Take the following representatives.

| Invariant | Representatives | Number |
|---|---|---:|
| Stationary | $\infty,1,z$ | 3 |
| One endpoint | $\{\infty,z^a\}$ for $a=0,1$ | 2 |
| Same parity | $\{z^a,z^{a+2t}\}$ for $a=0,1$, $1\le t\le128$ | 256 |
| Different parity | $\{1,z^{2t+1}\}$ for $0\le t<128$ | 128 |

For equal parity reverse the order to choose a gap of at most 256
in the exponents. For different parity normalize the even exponent
to zero and use inversion to choose the shorter gap.

For stationary points use the additive weights of Section 1 modulo $p$.
For a pole $z^a$ take logarithms to base 7 of $1-z^{j-a}$ modulo
$p-1$. Subtract two such weights for a pair, using zero at infinity.
This normalization changes the product by a fixed scalar raised to
the common mask size. It has no effect on differences. The script
checks the full generator order and every logarithm by exponentiation.
It chooses 51 distinct sites avoiding the poles. A recursion from
$1-X^2=(1-X)(1+X)$ helps choose sites. Its correctness as a
description of logarithms is immaterial to the certificate.

For weights $w$ and modulus $q$, use the lattice of all
$$
                   (v,16(w\cdot v+qk)),\quad v\in\mathbb Z^{51},
                   \quad k\in\mathbb Z .
$$
The reduced basis is checked for membership and absolute determinant
$16q$. This is the index by the triangular defining basis. Ratios of
successive leading Gram determinants give the squared lengths of
the orthogonalized basis. If all are greater than 204, the last
nonzero basis coefficient proves the exclusion. Otherwise an integer
outer enclosure enumerates candidates up to squared radius 204, and
the original integral Gram form tests each candidate. The enclosure
rounds Gram–Schmidt coefficients to a fixed denominator, rounds
weights down, and enlarges the allowed displacement at each step by
the sum of the absolute values of the previously chosen coefficients
in the scaled units. This covers even the worst rounding error.
The script also checks bounds for machine arithmetic.

In each case only zero is in the ball. The required relation would
give $(v,0)$ in that ball, a contradiction. For the missing pair
$\{0,\infty\}$ the weights are the sites themselves multiplicatively.
Three consecutive exponents already give a relation $(1,-2,1)$.
We need a different argument.

## 4. Two endpoint derivatives with an unknown slope

Suppose $0,\infty$ have the same value of $a$ and are both multiple.
Their first derivatives are nonzero by Section 3. The product of
selected sites is fixed. For any two masks, the locator ratio is
a unit in $K[a]$. Its logarithmic derivatives at the two points,
divided by the corresponding derivatives of $a$, are equal by the
chain rule. Thus for its signed difference $h$,
$$
 \alpha S_+(h)+\beta S_-(h)=0,\qquad
 S_\pm(h)=\sum_j h_j\zeta^{\pm j},\qquad \alpha\beta\ne0 ,
 \quad \zeta=z^2 .
$$
This is valid even when the slope is unknown or defined over an
extension. A relation at $\zeta$ alone does not imply its conjugate
at $\zeta^{-1}$ after reduction. We obtain both by measuring a
second copy with a different rotation.

Scale the puncture to exponent 128. Put
$$
 J=\{7,119,125,18,22,52\},\qquad
 U=\{0,\ldots,127\}\cup(128+J).
$$
Both $U$ and $U-1$ avoid the puncture. Choose independently and
uniformly two ordered distinct pairs of masks, the first agreeing
outside $U$, the second agreeing outside $U-1$. Each sample space
has size at least $N=L^2/2^{121}-L$ by the prefix argument.
Rotate the second difference forward one step to get two differences
$h,h'$ supported on $U$. Each determines its ordered pair. Record
only $q=h+h'$. Then
$$
 \alpha S_+(h)+\beta S_-(h)=0,\qquad
 \alpha S_+(h')+\beta\zeta^2 S_-(h')=0.
$$
Together with $q$, these determine the two moments of each vector
since $\alpha\beta(\zeta^2-1)\ne0$.

### How many preimages can one observation have?

Fold $h$ into 128 entries $v_j=h_j-h_{j+128}$ using zeros for
missing positions. Consider two different folded vectors over $q$
and their difference $w$. Multiplication by $\sum_{j<128} w_j X^j$
on $\mathbb Z[X]/(X^{128}+1)$ has nonzero integer determinant by
irreducibility. Modulo $p$ the matrix has corank at least two since
both $\zeta$ and $\zeta^{-1}$ are roots. Therefore $p^2$ divides the
determinant, for example by Smith normal form. Each column is a signed
permutation of $w$, so Hadamard gives
$$
              249^{64}<p^2\le \|w\|_2^{128}.
$$
The squared distance is at least 250.

Let $k$ be the number of nonzero entries of $q$. Center at the fold
of $q/2$. Each original entry contributes at most
$(1-|q_j|/2)^2$, saving at least $3/4$ for each nonzero entry.
Folding costs at most twice the original squared norm on the twelve
positions of doubled pairs. Thus the squared radius is at most
$R=146-3k/4$. For $m$ vectors in a ball of squared radius $R$,
the sum of all ordered squared distances is at most $2m^2R$ by
expanding the squares. Hence $m(125-R)\le125$ for $m>0$.

For fixed $v$ it remains to choose $h_{128+j}$ for $j\in J$.
Since $\sum h_j=0$ and $\sum jh_j=0\bmod256$, their sum and
their $j$-weighted sum modulo 128 are prescribed. Indeed the paired
coordinates give coefficients $2$ and $2j+128$ in the respective
equations. Among the $3^6$ assignments these two statistics give
505 singleton bins and 112 double bins. So each fold has at most
two completions. Let $m(q)$ count all preimages. We have
$$
 m(q)\le
 \begin{cases}
  10 & k\ge56,\\
  40 & 36\le k<56,\\
  41\cdot3^{12}& k<36 .
 \end{cases}
$$
For the last line fix all twelve positions of doubled pairs. This
leaves 122 single sites, squared radius at most 122 and no ambiguity
after folding.

### A reference distribution that pays for the product constraint

Give $q$ a reference probability $\nu(q)$ with independent coordinates
of masses $(1,4,6,4,1)/16$ on $-2,\ldots,2$. Every actual $q$
satisfies both $\sum q_j=0$ and $\sum j q_j=0\bmod256$.
Rotation preserves the latter equation because the rotated vector
has sum zero. The reference mass of these two conditions is at most
$$
          F_0=\frac{\binom{536}{268}}{256\cdot16^{134}}
                   +(9/16)^{64}.
$$
Indeed impose the first equation by integrating the characteristic
function with a common angular variable and the second by averaging
the 256 characters. The trivial character gives the first summand.
At nonzero frequency $l$, the coordinate factors are
$\cos^4(\theta+\pi lj/256)$ with a common $\theta$.
For odd $l$ pair the first 128 sites at gap 64. Each pair contributes
at most $((1+1/\sqrt2)/2)^4<9/16$. For even $l$ pair them at gap
$128/\gcd(l,256)$ in blocks twice that long. The angle difference
is an odd multiple of $\pi/2$, giving at most $1/16$ per pair.

Under $\nu$ the support size is binomial with parameters $134,5/8$.
Write $T(b)=\Pr_\nu[k<b]$. The total reference mass counted with
multiplicity therefore satisfies
$$
            \sum_q m(q)\nu(q)
       \le 10F_0+40T(56)+41\cdot3^{12}T(36)<2^{-9}.             \tag{1}
$$

On the other hand, in each prefix class of size $m$, at most $m^2/2$
ordered pairs disagree in a given coordinate. Removing the diagonal
gives a disagreement probability at most
$d=L/(2(L-2^{121}))$ in either sample. The differences have symmetric
signs. If the probabilities are $u,v$ at a site, the expected cost
$-\log_2\nu_j(q_j)$ is
$$
    (1-u-v+3uv/2)\log_2(8/3)+2u+2v-2uv.
$$
It is increasing in each variable on $[0,d]$. Thus the average cost
of an observation under the actual sampling is at most
$$
      134\left[(1-2d+3d^2/2)(177/125)+4d-2d^2\right]<274 ,
$$
using $(8/3)^{125}<2^{177}$. By arithmetic versus geometric mean,
the left side of (1) is at least $N^2\,2^{-274}>2^{-9}$, a
contradiction. This argument spends both the fixed cardinality
and the fixed product. Dropping the latter would lose nearly eight
bits in the reference mass.

## 5. Consequences and verification

If all poles lie in $\mathcal P$, the only possible repeated value
for $s=3$ is now at $0,\infty$ with one point simple. By the local
minimal polynomial computation the total degree can drop by at most
one, whereas it must drop from five to three. This proves the claim.

The [second Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaTwoMoments.lean)
proves the rotation calculation, the integer form of the packing
estimate and the size comparison. The [scalar verifier](../../../scripts/probes/probe_mca_two_moments.py)
checks the Fourier and endpoint inequalities including the small
histogram. The lattice certificate, determinant argument, Fourier
estimates and application to received words are outside the Lean
theorems. The argument still allows $s=2$, general off-grid
coincidences and higher common degrees. In particular the proof
does not determine the unrestricted Grand MCA threshold.
