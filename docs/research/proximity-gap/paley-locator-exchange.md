# Paley sums on Reed–Solomon list evaluations and MCA scalars

Let $H\le\mathbb F_p^\times$ have order $h$, with $p$ an odd prime.
Choose $C\in H$, $0<t<h$, and $z\in\mathbb F_p^\times\setminus H$. Write
$$
 \mathcal S(C,t)=\{S\subset H: |S|=t,\ \prod_{x\in S}x=C\},
 \quad L_S(X)=\prod_{x\in S}(X-x),\quad
 A(C,t,z)=\{L_S(z):S\in\mathcal S(C,t)\}.
$$
All classes are nonempty. For exponents $0,\ldots,h-1$ the sums of
$t$ distinct exponents fill an interval of length $t(h-t)+1\ge h$.
Indeed one can move from the first $t$ exponents to the last $t$ by
increasing one exponent at a time, starting at the right.

Take two such families on $H$, allowing $C_i,t_i,z_i$ to vary independently.
Use the labels $b_i+c_iL_S(z_i)$ with $c_i\ne0$ and **distinct centers**
$b_1\ne b_2$. On either side use the uniform law on distinct labels
or the law obtained from a uniform support $S$. Write $\nu_i$ for
these laws and $\chi$ for the quadratic character with $\chi(0)=0$.

**Paley bound.** Fix $0<a<1/2$ and $\epsilon>0$.
If $ah\le t_i\le(1-a)h$ and $h\ge p^{1/6+\epsilon}$, then for some
$\delta=\delta(a,\epsilon)>0$,
$$
 \left\|(\sqrt{\nu_1(x)}\,\chi(x-y)\sqrt{\nu_2(y)})_{x,y}\right\|_{\rm op}
      \ll_{a,\epsilon} p^{-\delta}.                               \tag{1}
$$
For a uniform law on each side this is the usual matrix norm divided
by the square root of the product of the sizes. It controls arbitrary
bounded vertex weights. If one side is an ordinary shifted subgroup
coset of size $h$, the sufficient condition is $h\ge p^{1/5+\epsilon}$.

**Finite count.** For $h=2^{30}$, $p\ge h^2$ and
$t=h/d+1$ or $h/d+2$, $d\in\{2,4,8,16\}$,
$$
                  |A(C,t,z)|\ge 245\,302\,447\,788\,691.                  \tag{2}
$$
This holds for **every** permitted $C,z$. It exceeds both
[named budgets](new-quotient.md#the-two-named-prime-fields) at the
corresponding primes. It gives no numerical error bound in (1).

The [shift average and product growth bounds](paley-locator-shifts.md)
strengthen (2) and give full label sets at most evaluation points.

The argument starts from an operation available for these particular
codes. Swap four sites of an agreement support for four outside sites
of equal product. The new support is in the same list. Its locator
value is the old one multiplied by a ratio. Ignoring validity for a
moment makes that ratio independent of the original support. Two
facts make this useful. A positive fraction of the swaps are valid
at every support, and even before imposing validity no individual
multiplier has much probability. This supplies two independent
factors on each side of a Paley matrix.

These are written results. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyLocatorExchange.lean)
checks the transfers for both laws, the comparison of eight slots
with a four-slot collision count, and the support and integer
inequalities given the mass estimates. The [probe](../../../scripts/probes/probe_paley_locator_exchange.py)
checks the exchange counts and independently recovers the full sets
of bad scalars by interpolation in 997 cases.

## The coding interpretation

For $t\ge3$ put $d_0=(-1)^tC$,
$$
 u(x)=\frac{x^t+d_0}{x},\qquad
 f_S(X)=\frac{X^t+d_0-L_S(X)}{X}.
$$
The numerator loses its leading and constant terms. Thus $f_S$ has
degree at most $t-2$. Conversely if a message $f$ of degree below
$t-1$ agrees with $u$ on at least $t$ sites, the monic polynomial
$X^t+d_0-Xf(X)$ of degree $t$ is their locator. Its constant term
forces the prescribed product. This is the entire list.
For $k=h/d$, $t=k+1$ at the four rates in (2), dyadic $h\ge32768$
and $p>21h/5$, the [maximum list theorem](punctured-product-lists.md)
gives the worst list size $\binom ht/h$ for these words.

For MCA, instead set the dimension to $t-2$ and take the received rows
$$
 U(x)=u(x)/(x-z),\qquad W(x)=1/(x-z).
$$
For the scalar
$$
 \lambda_S=-f_S(z)=-\frac{z^t+d_0}{z}+\frac{L_S(z)}{z},              \tag{3}
$$
the folded row $U+\lambda_S W$ on $S$ agrees with the polynomial
$(f_S(X)-f_S(z))/(X-z)$ of degree at most $t-3$. A common
explanation on any $t$ sites would in particular fit $W$ by a
polynomial $q$ of degree below $t-2$. Then $(X-z)q(X)-1$ has $t$
roots despite being nonzero of degree at most $t-2$.

Conversely a folded fit $F$ at $\lambda$ forces
$X^t+d_0+\lambda X-X(X-z)F(X)$ to be $L_S$. The constant term
recovers $C$ and evaluation at $z$ recovers (3). Thus (3) describes
**all bad scalars** at $h-t$ errors for this pair. Repetition gives
the same conclusion at every positive width. Take $t=k+2$ for
dimension $k$. The construction uses the divided difference from
[the padded MCA transfer](padded-deep-mca.md).

Different prescribed products at the same $t,z$ give distinct
centers in (3). In general one must compare $(z_i^{t_i}+d_{0,i})/z_i$.
At length $2^{30}$ the resulting MCA failures occur at
536,870,910, 805,306,366, 939,524,094 and 1,006,632,958 errors in
rate order. Other constructions already fail earlier. The gain here
is uniformity over the evaluation point and product.

## An operator bound for independent factors

Let $U,V,W,Q\subset\mathbb F_p^\times$ have sizes $m,m,n,n$.
For $T\ne0$ put
$$
 D=\frac1{mn}\|(\chi(vu-T-qw))_{(u,v)\in U\times V,\ (w,q)\in W\times Q}\|_{\rm op}.
$$
For every integer $r\ge1$ with $n^{2r}\ge p$,
$$
     D^{4r}\ll_r \frac1m+
        \sqrt{\frac{p(\log(2p)+m^2/p)}{m^2n}}.                      \tag{4}
$$
Unlike the [small doubling estimate](paley-shifted-energy.md), this
only needs independent factors. Weights in the operator norm may
depend on both coordinates of a vertex.

For fixed $v,q$ move the row set to $Y_{v,q}=(vU-T)/q$ and absorb
the sign of $q$. Put
$$
 G(x,y)=\mathbb E_{w\in W}\chi((x-w)(y-w)),\quad
 \lambda(x,y)=\#\{(v,q):x,y\in Y_{v,q}\}.
$$
Block Cauchy–Schwarz bounds $D^2$ by the mean of the squared
block norms normalized by $mn$ in the square. Indeed the sum of
the squared products of the two input block lengths is one for
unit vectors. The fourth power of a normalized block norm is at
most the normalized squared Frobenius norm of its Gram matrix,
$\mathbb E_{x,y\in Y_{v,q}}|G(x,y)|^2$. Jensen twice gives
$$
        D^{4r}\le\frac1m+\frac1{m^3 n}
            \sum_{x\ne y}\lambda(x,y)|G(x,y)|^{2r}.
$$
As in the [complete moment calculation](paley-shifted-energy.md#a-finite-estimate-for-the-character-matrix),
$\sum_{x,y}|G(x,y)|^{4r}\ll_r p$.
Expanding gives the average of squared complete character sums
with $4r$ roots. Even multiplicities throughout occur with
probability $O_r(n^{-2r})$. Otherwise the squarefree estimate,
with a correction for repeated roots, bounds the square by $O_r(p)$.

For a set $E$ put $R_E(s,c)=|E\cap(sE+c)|$.
A shared point of two copies gives $u=su'+c$ with
$$
      s=\frac{qv'}{q'v},\qquad c=\frac{T(1-q/q')}{v},\qquad
      \frac1v=\frac{s}{v'}+\frac cT .
$$
For fixed $s,v,v'$ there are at most $n$ possible pairs $q,q'$.
Counting ordered unequal points in the intersection gives
$$
 \sum_{x\ne y}\lambda(x,y)^2
 \le n\sum_{s\ne0,c} R_U(s,c)(R_U(s,c)-1)R_{V^{-1}}(s,c/T).
$$
For any $m$-set $E$,
$$
 \sum_{s\ne0,c:\ R_E(s,c)\ge2}R_E(s,c)^3
     \ll m^4(\log(2p)+m^2/p).
$$
Indeed count ordered pairs of points on $E\times E$ up to
occupancy $2(1+m^2/p)$. At larger levels $l$, absorption in
[Lewko's incidence estimate, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2)
gives $O(m^4/l^3+m^2/l)=O(m^4/l^3)$ rich lines, since $l\le m$.
Sum dyadically. Apply Hölder to the preceding overlap sum when
both occupancies are at least two. The terms with second
occupancy one cost at most $nm^4$ by counting point pairs.
Cauchy–Schwarz with the complete moment proves (4).

The same result holds for independent factors of maximum atom
at most $1/m,1/m,1/n,1/n$, respectively. Each law is a mixture
of uniform laws on sets of the indicated size. Indeed an extreme
point of the capped probability simplex cannot have two entries
strictly between the bounds, and the total excludes just one.
Condition on the four mixture indices and apply Cauchy–Schwarz
to the conditional input lengths. Identifying equal products
gives the same norm as indexing by pairs, since averaging over
each fiber is a contraction with an isometric right inverse.

## Four exchanges

Choose four ordered $x_j$ and four ordered $y_j$ in $H$, uniformly
with replacement subject to $\prod x_j=\prod y_j$. There are $h^7$
possibilities. Let $\pi$ be the law of
$$
                     g=\prod_{j=1}^4\frac{z-y_j}{z-x_j}.
$$
Interchanging the tuples gives inversion symmetry. We claim
$$
 \|\pi\|_\infty\ll\frac{\log(2p)}{h^2}+\frac1p,\qquad
 \|\pi\|_\infty\le\frac{68^2}{h^2}
       \quad(h=2^{30},\ p\ge h^2).                                 \tag{5}
$$

Write $r_j=y_j/x_j$. These are uniform subject to $\prod r_j=1$,
so any two are independent. Given the ratios, the $x_j$ are
independent uniform draws. For a single $x$ let $P_r$ be the law
of $(z-rx)/(z-x)$ and write $e_r=\|P_r*P_r\|_2^2$, using multiplicative
convolution and counting norms. By Cauchy–Schwarz on the convolution
of two pairs, followed by Parseval and Cauchy–Schwarz within each
pair, the conditional maximum atom is at most
$(e_{r_1}e_{r_2}e_{r_3}e_{r_4})^{1/4}$. Applying Cauchy–Schwarz to
the expectation over the ratios, then using independence inside
each pair, gives
$$
              \|\pi\|_\infty\le(\mathbb E_r\sqrt{e_r})^2.            \tag{6}
$$
Here $e_1=1$. For $r\ne1$,
$(z-rx)/(z-x)=r(x-z/r)/(x-z)$. Average over an additional common
scaling by a uniform element of $H$. The ordered anchors $z/r,z$
become a uniform distinct pair in $zH$ and the partners remain
uniform in $H$. Thus $\mathbb E_{r\ne1} e_r$ is precisely the
[paired-product collision probability](paley-paired-products.md#a-uniform-deletion-bound).

### Keeping separate counts on each line

Use the $h^2$ points $(a+b,ab)$ for unordered distinct anchors in
$zH$ and $(c+d,cd)$ for unordered partners in $H$, allowing $c=d$.
The sets are disjoint. For a fixed anchor pair the product on the
partners equals
$$
 \frac{a^2-a(c+d)+cd}{b^2-b(c+d)+cd}.
$$
The two affine forms vanish at the anchor point and are independent,
so the product specifies a line through that point. Write $i,j$ for
the numbers of anchor and partner points on a line and $k=i+j$.
Each line has $k\le2h$ since a fixed sum determines the second
entry, and a nonvertical line imposes $(c-u)(d-u)=v$ for some $u,v$,
with the same equation for the anchors. In the degenerate case $v=0$
the unordered pair must contain $u$.

A line contributes at most $8ij^2$ ordered collisions including
anchor order. Therefore
$$
 \mathbb E_{r\ne1}e_r\le\frac{\sum_\ell 8i_\ell j_\ell^2}{h^5(h-1)},
 \qquad 8ij^2\le \frac{32}{27}k^3 .
$$
The inequality follows from $(j-2i)^2(4j+i)\ge0$. The cubic
occupancy argument from (4) applies here as well, using $k\le2h$,
and gives $O(h^4(\log(2p)+h^2/p))$ for the numerator. This and
(6) prove the asymptotic claim.

For $h=2^{30}$ and $p\ge h^2$, lines with $k<24$ cost at most
$8\cdot24\sum ij\le48h^4$, since each anchor and partner determine
a unique line. For real $u\ge24$ the number $R$ of lines with
$k\ge u$ satisfies $R\le64h^4/u^3$. Indeed if $R\ge4h$, Lewko gives
$$
       (u-2)R\le 3(h^2R)^{2/3}+h^2\le(11/3)(h^2R)^{2/3},
$$
and $u-2\ge 11u/12$. For $R<4h$ use $u\le2h$ when $R>0$.
Integrating the tail on $[24,2h]$ yields
$$
 \sum_{k_\ell\ge24} k_\ell^3\le64h^4(1+3\log(2h/24)).
$$
The natural logarithm here is below 19, since $2h/24<2^{27}$
and $\log 2<0.7$. Thus
$$
 \mathbb E_{r\ne1} e_r
 \le\left(48+\frac{32}{27}\,64(1+3\cdot19)\right)\frac{h}{h-1}\frac1{h^2}
 \le\frac{67^2}{h^2}.
$$
Jensen on the nonidentity ratios in (6) proves (5).

## Returning to actual supports

For a support $S$ require the $x_j$ to be different sites in $S$
and the $y_j$ to be different sites of $H\setminus S$. With
$\alpha=t/h$ the probability of validity is at least
$$
                 \rho=(\alpha(1-\alpha))^4-12/h.
$$
Before excluding repetitions, orthogonality gives the count
$$
 \frac1h\sum_{\psi\in\widehat H}
 \left(\sum_{x\in S}\psi(x)\right)^4
 \overline{\left(\sum_{y\in H\setminus S}\psi(y)\right)^4}.
$$
The nontrivial summands are nonnegative since the two inner sums
are negatives. The trivial term gives $h^7(\alpha(1-\alpha))^4$.
Each of the twelve possible within-tuple equalities costs at most
$h^6$. A valid swap preserves $C,t$ and multiplies $L_S(z)$ by $g$.

Let $\mu$ be either label law **before** affine rescaling. Then
$$
                       \mu*\pi\ge\rho\,\mu                           \tag{7}
$$
pointwise. For uniform distinct labels, fix one representative
support for each label $y$. At least $\rho$ of the multiplier
mass sends $y$ back into the label set. Inversion symmetry gives
the corresponding incoming mass. For uniform supports, reverse
each valid exchange by interchanging its tuples. The incoming
mass at every support is at least $\rho$ times its original mass.
Summing over a label fiber gives (7) including all repetitions.

For large $h$, $\rho$ is bounded below in terms of $a$. By (7),
$\|\mu\|_\infty\le\|\pi\|_\infty/\rho$. Thus both independent factors
of $\mu*\pi$ have maximum atom at most $1/M$ for
$$
           M=\left\lfloor c_a\min(h^2/\log(2p),p)\right\rfloor
$$
with $c_a>0$ sufficiently small. Replacing both original laws by
their convolutions costs at most $(\rho_1\rho_2)^{-1/2}$ in the
operator estimate, by diagonal rescaling. Take $T=b_2-b_1$ and
absorb $c_i$ into the factors. Formula (4) with $m=n=M,r=2$
bounds the eighth power of the norm in (1) by
$$
         O_a\left(\frac1M+\sqrt{\frac{p\log(2p)}{M^3}+\frac1M}\right).
$$
The hypothesis on $h$ gives $M^4\ge p$ for large $p$ and saves a
power. For an ordinary coset on the second side, use the product
of a uniform grid element and an independent uniform coset element.
Now $m=M,n=h,r=3$ proves the stated $1/5$ result.

## Two explicit bounds at length $2^{30}$

Let $h,p,t$ satisfy (2). First, for a uniform $t$-subset,
$$
            \Pr\Big(\prod_{x\in S}x=C\Big)\ge (1-2/h)/h.               \tag{8}
$$
For odd $t$, rotation is transitive on the products. Otherwise
$\gcd(t,h)=2$. In character inversion on $H$, a character of
order $m$ has coefficient proportional to
$[X^t] (1-(-X)^m)^{h/m}$ by multiplying $1+X\psi(x)$ over $H$.
Only the quadratic character can correct the trivial term.
Its relative contribution in absolute value is
$\binom{h/2}{t/2}/\binom ht\le1/\binom{h/2}{t/2}\le2/h$.

### Eight remaining slots

Complementing replaces $C$ by $(\prod H)/C$ and sends each value
$v$ to $L_H(z)/v$. We may therefore assume $t\le h/2$.
For four ordered uniform independent sites let $f(c,v)$ be the
joint probability of grid product $c$ and locator product $v$.
Independent four-tuples have equal grid product with probability
$1/h$, and given equality, the quotient of their locator products
has law $\pi$. Thus
$$
       \sum_{c,v} f(c,v)^2=\pi(1)/h.                                  \tag{9}
$$
The joint probability at $(D,w)$ for eight independent sites is
$\sum_{c,v}f(c,v)f(D/c,w/v)\le\sum f^2$. Conditioning on grid
product $D$ bounds each locator atom by $\pi(1)$.

Choose $t-8$ distinct ordered sites uniformly, then append eight
sites as above conditional on the required residual grid product.
The probability that all sites are distinct is
$$
 \frac{t!\,|\mathcal S(C,t)|}{(h)_{t-8}h^7}
 \ge(1-2/h)\frac{(h-t+8)_8}{h^8}
 \ge(1-2/h)/256,
$$
with falling factorials. Conditioned on success the supports are
uniform. By (5) the number of labels is therefore at least
$\lceil h(h-2)/(256\cdot68^2)\rceil=973\,961\,855\,317$.

### Removing the loss from eight slots

The cost of requiring eight sites to miss a half-full support can
be avoided. Use Fourier inversion on $H\times\mathbb F_p^\times$.
For each character $\xi$ of this group put
$$
 u_x=\xi(x,z-x),\qquad m_\xi=h^{-1}\sum_{x\in H}u_x,\qquad
 b_\xi=\binom ht^{-1}[X^t]\prod_{x\in H}(1+Xu_x).
$$
These are the Fourier coefficients of the one-site law and the
uniform $t$-subset law respectively. Thus $m_\xi^4$ corresponds to
$f$ in (9). Parseval gives
$$
 \frac1{h(p-1)}\sum_\xi |m_\xi|^8=\pi(1)/h.
$$

Put $\alpha=t/h$ and $R=\alpha/(1-\alpha)$. On $|X|=R$,
the geometric mean of the squared moduli $|1+Xu_x|^2$
is at most their arithmetic mean, bounded by
$(1+R)^2-2R(1-|m_\xi|)$. The coefficient bound on the circle gives
$$
 |b_\xi|\le (h+1)
     \exp(-h\alpha(1-\alpha)(1-|m_\xi|)).
$$
Here $\binom ht R^t/(1+R)^h\ge1/(h+1)$ since $t$ is a mode of
the binomial law. For $|m_\xi|\le1023/1024$, the bound is at most
$(h+1)\exp(-32768)<2^{-400}$ since $\alpha(1-\alpha)\ge1/32$.
For the other characters use $|b_\xi|\le1\le1.01|m_\xi|^8$.

Consequently every joint atom is at most
$1.01\pi(1)/h+2^{-400}$. The last term is already smaller than
$1/h^3$. Dividing by (8) and applying (5) bounds each conditional
atom by
$$
          \frac{1.01\cdot68^2+1}{(1-2/h)h^2}\le\frac{4700}{h^2}.
$$
Thus the support has size at least
$\lceil h^2/4700\rceil=245\,302\,447\,788\,691$, proving (2).
The error is averaged over characters with the normalized inversion
factor, so this step has no further field-size restriction.

## Limits of the transfer

The shift in (4) allows us to count hits of the reciprocal
multipliers using $c/T$. When the centers coincide the very same
overlap count can be much larger. For example, taking all factors
equal to one subgroup and $T=0$ makes all copies identical.
The result for labels generated by a grid of order $h$ concerns
sets that can be far larger than the original grid. It gives no
$1/6$ threshold for ordinary subgroup cosets. For arbitrary
rectangles a counterpart of (7) with a sufficiently dispersed
multiplier law remains missing.
