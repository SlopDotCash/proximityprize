# Four coset moments at sixteenth rate

Take a prime $P_{\rm BLS}\le p<2^{256}$ with $n=2^{30}\mid p-1$,
where $P_{\rm BLS}$ is the BLS12-381 scalar prime. Put
$$
 h=2^{21},\qquad k=32h,\qquad t=34h=71\,303\,168,\qquad
 B=\lfloor p/2^{128}\rfloor.
$$
At $t$ agreements the error count is 1,002,438,656, one below the
[known failure](grand-list-experiments.md#what-still-needs-a-proof).
We bound the number of messages in one class of residual polynomials
at this agreement count. The bounds hold separately at each prime.

Normalize any multiplicative coset of size $n$ to $\mu_n$ by scaling
the variable. Consider messages of degree below $k$ and a fixed
received word $w$. At any positive interleaving width, pack rows
as coefficients of an indeterminate as in
[the marked-set reduction](exchanged-hits.md#1-marked-sets-and-common-columns).
The hypotheses below apply to the resulting word. Polynomial operations
may take place in an extension of $\mathbb F_p$.

## Center and separation hypotheses

Suppose there are common polynomials $A,Q$ and integers $s,\ell$ with
$$
 A(x)=x^s Q(x)w(x)\quad(x\in\mu_n),\qquad
 Q(0)\ne0,\quad q=\deg Q,\quad \deg A=t+\ell .
$$
At a grid zero of $Q$, only the displayed equality is required.
Use one of the following two cases.

* In the rational case require $A(0)\ne0$, $0\le\ell<2h$,
  $q\le\ell$ and $1\le s\le 2h+\ell-q$.
* In the polynomial case take $s=\ell=0$ and $Q=1$.
  There is no condition on $A(0)$.

For each message $f_i$ with at least $t$ hits mark any $t$ actual
hits as $S_i$. Write $R_i=A-X^sQf_i$. Two messages are in the
same class if $R_i/R_j$ is invariant under $X\mapsto\omega X$ for
every $\omega\in\mu_h$. This is an equivalence relation. Define
$$
 d_h(S_i,S_j)=\min_{c\in\mathbb Z^{\mu_{512}}}
 \sum_{x\in\mu_n}\left|1_{S_i}(x)-1_{S_j}(x)-c_{x^h}\right|.
$$
This removes the best integer constant on each fiber of $x\mapsto x^h$.
No individual marked set has to be a union of fibers.

**Result.** Representatives of distinct classes necessarily have
$d_h(S_i,S_j)>2h-\ell-q$. The following caps apply to each class,
hence to any subfamily of diameter at most $2h-\ell-q$ in this distance.
The last column is a necessary number of classes for a list larger
than $B$.

| Case | Messages per class at most | Classes needed |
|---|---:|---:|
| Rational, $0\le\ell<h$ | 19186635996035279680523938476322227 | 8032 |
| Rational, $h\le\ell<2h$ | 9823557629970063196428256499876980224 | 16 |
| Polynomial | 1953784530035374704920294692865370 | 78871 |

The separation condition is vacuous when $2h-\ell-q<0$.
These statements give no upper bound on the number of classes in an
arbitrary list. The unrestricted first failure remains open.

## Rotation from two degree bounds

The residuals have the same leading coefficient $a$ and degree
$t+\ell$. Indeed $\deg(X^sQ f_i)\le k-1+s+q$. Factor each as
$$
 R_i=aL_{S_i}G_i,\qquad L_S=\prod_{x\in S}(X-x),\qquad \deg G_i=\ell .
$$
All roots are nonzero, by $A(0)\ne0$ in the rational case and by
$\ell=0$ in the polynomial case. With $a_0=2h+\ell-s-q$ we have
$$
 \frac{R_i}{R_j}=1+O(X^{-a_0-1})\quad\text{at infinity}.
$$
In the rational case the ratio is also $1+O(X^s)$ at zero.

Choose minimizing integers $c_y$ and divide the ratio by the invariant
factor $P=\prod_{y\in\mu_{512}}(X^h-y)^{c_y}$. Write the result as
$U/V$ with no zeros at zero in either polynomial. The remaining
signed exponents of the linear grid factors have absolute sum $d_h$,
and $G_i,G_j$ cost at most $2\ell$ in total. Therefore, under the
diameter hypothesis for this pair,
$$
 \deg U+\deg V\le d_h(S_i,S_j)+2\ell\le a_0+s .
$$
For $\omega\in\mu_h$ put $J=U(\omega X)V(X)-U(X)V(\omega X)$.
The ratio $J/(U(X)V(\omega X))$ is the rotated residual ratio
divided by the original residual ratio, minus one, since $P$ cancels.
Thus $X^s\mid J$ (automatic at $s=0$), while a nonzero $J$ would have
degree at most $\deg U+\deg V-a_0-1\le s-1$. This proves invariance.

## Passing to a quotient set

In one class divide every residual by the common monic gcd. Indeed
over an algebraic closure, differences of root multiplicities are
constant on every $\mu_h$-orbit by invariance. Subtracting the
pointwise minimum leaves multiplicities constant on each orbit.
All orbits involved have size $h$. Thus the resulting polynomials
are $a\prod_{y\in M_i}(X^h-y)$ for multisets $M_i$ of nonzero labels
of the same cardinality $m$. Each multiset determines the residual
and hence its message.

The common top coefficients fix power sums of the original roots through
order $a_0$ by Newton's identities. In the rational case common bottom
coefficients through degree $s-1$ likewise fix inverse power sums
through $s-1$, and the common constant and leading coefficients fix
the product of the roots. These constraints persist on removing the
gcd. Each orbit contributes $hy^r$ at order $hr$ and has root product
$(-1)^{h+1}y$. In the rational case
$a_0+s-1=2h+\ell-q-1\ge2h-1$, so one direction reaches $h$.
After inverting all labels if necessary, their sum and product are
fixed. In the polynomial case $a_0=2h$ fixes both the sum and the
sum of squares.

Every label outside $\mu_{512}$ and every copy beyond the first of
a grid label costs $h$ roots beyond the distinct marked hits, since
the orbits lie entirely on or entirely off the grid. Removing the gcd
can only decrease that cost. For $\ell<h$ the labels are therefore a
set of at most 34 grid labels. Otherwise $m\le35$ and there is at most
one exception. If $m>0$, remove the exception or any single label when
there is none. The removed label belongs to the prescribed product
times $\mu_{512}$, giving at most 512 choices. Each choice fixes the
sum and product of the remaining set of size $m-1\le34$. At $m=0$
the class contains at most one message.

## Fourth moments on four multiplicative cosets

For any fixed $0\le m\le34$, the following bounds count $m$-subsets
of $\mu_{512}$ with arbitrary prescribed values. Targets outside
the respective groups give zero. The calculation uses $z$ as a
positive rational weight.

| Data fixed | $z$ | Subsets at most |
|---|---:|---:|
| Sum | $144/1000$ | 1117327901194493854433028163786932830 |
| Sum and product | $142/1000$ | 19186635996035279680523938476322227 |
| Sum and sum of squares | $141/1000$ | 1953784530035374704920294692865370 |

Partition $\mu_{512}$ into four cosets $C$ of $H=\mu_{128}$. Form
$$
 F_C=\prod_{x\in C}
 (1+ze^{i\theta}\chi(x)e_p(\alpha x+\beta x^2)),
 \qquad e_p(u)=\exp(2\pi i u/p).
$$
Average independently over the circle for $\theta$ and over
$\mathbb F_p$ for $\alpha$. Average over $\beta\in\mathbb F_p$ only
for the square test, otherwise take $\beta=0$. Use all characters
$\chi$ of $\mu_{512}$ only for the product test, otherwise take the
trivial character. Orthogonality extracts $z^m$ times the desired
count from $\prod_C F_C$ by inserting a unit phase for the targets.
The triangle inequality and Hölder bound this by
$\prod_C(\mathbb E|F_C|^4)^{1/4}=\mathbb E|F_H|^4$.
Rescaling by a coset representative changes the two additive
parameters by invertible scalings and shifts $\theta$ by the argument
of the character at that representative, preserving these averages.

### Relations that survive only in finite characteristic

Expand the fourth moment into two forward and two reverse subsets
of $H$. Write $g$ for a generator and $u_j$ for forward minus reverse
occupancy at $g^j$, so $|u_j|\le2$. The cardinality and sum equations
give $\sum u_j=0$ and $\sum u_jg^j=0$. Set $c_j=u_j-u_{j+64}$
for $0\le j<64$ and $E=\sum c_j^2$.

If $c\ne0$, its polynomial of degree below 64 is nonzero at every
primitive complex 128th root by irreducibility of $X^{64}+1$.
The product of these evaluations is an integer divisible by $p$
by reduction at $g$, as in [the norm argument](exchanged-hits.md#3-transfer-and-finite-charge-maxima).
The primitive roots are a scalar multiple of $\mu_{64}$ over the
complex numbers. Orthogonality makes the mean squared magnitude
$E$, hence $p\le E^{32}$. Since $249^{32}<P_{\rm BLS}$ we need
$E\ge250$. Also $E\equiv\sum u_j=0\pmod 2$.

An antipodal pair supplies four positive slots and four negative
slots for its folded coefficient. Dropping all constraints except
these energy restrictions bounds the contribution of $c\ne0$ by
$$
 T=\sum_{r\ge250,\ r\text{ even}}[Z^r]K(Z)^{64},\qquad
 K(Z)=\sum_{i,j=0}^4\binom4i\binom4j z^{i+j}Z^{(i-j)^2}.
$$
This includes possible nonlifting relations at the chosen prime.

### Exact diagonal contributions

For $c=0$ the two differences at each antipodal pair are equal,
say $d_j\in[-2,2]$, with $\sum d_j=0$. The weights of $0,\pm1,\pm2$
are respectively
$$
 a=(1+4z^2+z^4)^2,\qquad b=(2z+2z^3)^2,\qquad c=z^4 .
$$
Here $c$ denotes a scalar weight. These follow by choosing the forward
and reverse slots at one point with difference $d_j$ and squaring.
Write $P_0(Y)=a+b(Y+Y^{-1})+c(Y^2+Y^{-2})$.
For the sum test the diagonal weight is $D=[Y^0]P_0(Y)^{64}$.

For the product test the pair contributes $(-g^{2j})^{d_j}$.
The 64 bases run once through $\mu_{64}$. Average over its characters.
For a character of order $2^r$, its values run through every
$2^r$th root with multiplicity $64/2^r$. Put
$$
 P_{r+1}(Y^2)=P_r(Y)P_r(-Y).
$$
Pairing opposite roots shows inductively that the product of
$P_0(\xi Y)$ over all $2^r$th roots $\xi$ equals $P_r(Y^{2^r})$.
Consequently the exact diagonal is
$$
 D=\frac1{64}\sum_{r=0}^6\varphi(2^r)[Y^0]P_r(Y)^{64/2^r}.
$$

For the square test we additionally have $2\sum_{j<64}d_j g^{2j}=0$.
Fold at order 64 to get coefficients $d_j-d_{j+32}$ for $0\le j<32$.
Their squared norm is at most $32\cdot16=512$. The same norm argument
would give $p\le512^{16}$ for a nonzero vector, impossible.
Thus $d_j=d_{j+32}$, and the exact diagonal is
$$
 D=[Y^0]\left(a^2+b^2(Y+Y^{-1})+c^2(Y^2+Y^{-2})\right)^{32}.
$$

In each row the integer bound is $\lfloor z^{-34}(D+T)\rfloor$
because $0<z<1$ and $m\le34$. Multiplying the joint bound by 512
when an extra label is allowed gives the remaining class bound.
For any class cap $C$ the necessary number of classes is at least
$1+\lfloor P_{\rm BLS}/(2^{128}C)\rfloor$.

## Verification

Run the [exact arithmetic verifier](../../../scripts/probes/fourth_order_lists/sixteenth_coset_moments.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/sixteenth_coset_moments.py

The verifier clears the denominator of $z$ separately in each of the
512 slots and computes the energy polynomial using $KG'=64K'G$
for $G=K^{64}$. It also checks the character recurrence by directly
enumerating the two forward occupancies on $\mu_8$ and matching
the reverse ones. The analytic and polynomial arguments are written
proofs.
