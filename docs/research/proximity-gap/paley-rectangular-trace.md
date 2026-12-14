# A weighted rectangular trace for Paley sums

For shifted geometric progressions and the weights in
[the shifted-ratio theorem](paley-ratio-compression.md), the
sufficient minimum length for arbitrary generators improves from
$p^{35/106+\epsilon}$ to **$p^{17/52+\epsilon}$**. In particular,
for $t,\alpha,\gamma,g,h\in\mathbb F_p^\times$, $p$ odd prime,
$m\le\operatorname{ord}(g)$, $n\le\operatorname{ord}(h)$,
$|u_i|\le1$ and $\theta\in\mathbb R$,
$$
 \min(m,n)\ge p^{17/52+\epsilon}
 \ \Longrightarrow\
 \left|\frac1{mn}\sum_{i=0}^{m-1}\sum_{j=0}^{n-1}
   u_i e^{2\pi i j\theta}\chi(\alpha g^i-t-\gamma h^j)\right|
       \ll_\epsilon p^{-\delta}
$$
for some $\delta(\epsilon)>0$.

For the [prescribed-product list and MCA families](paley-locator-exchange.md),
the corresponding consequence for their ordinary Paley mean at
distinct centers is **$h\ge p^{17/104+\epsilon}$** in the notation
where $h$ is the grid size. The estimate is uniform in both
off-grid evaluation points. When the grids and evaluation points
coincide, $h\ge p^{5/32+\epsilon}$ suffices. For these statements
one can independently count distinct labels or count labels with
support multiplicity. The ordinary means have no extra weights.
The full operator estimate at $p^{1/6+\epsilon}$ already allows
arbitrary vertex weights. An improvement for those weights under
a further hypothesis is given below.

The idea is to keep the two dimensions of the difference problem
separate. A common multiplier allows a narrow second dimension.
Averaging over all the original denominators makes the difference
weights compatible with many more slopes. For locator labels a
different argument shows that either there is ample mass spread
over many labels, or the law is nearly a mixture of uniform laws
on complete multiplicative cosets.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRectangularTrace.lean)
checks the column identity, fourth-power inequality and balancing
arithmetic. The [probe](../../../scripts/probes/probe_paley_rectangular_trace.py)
checks the weights, trace, slopes and both Cauchy bounds on 58
level sets. The asymptotic arguments are written.

## Mass on a rectangular set of differences

Keep the [ratio notation](paley-ratio-compression.md#a-concentration-bound-for-shifted-ratios).
Thus $p^\beta\le N\le\sqrt p$, $|A|,|X|\asymp N$,
$|AA|,|XX|\ll N$, $A,X\subseteq\mathbb F_p^\times$ and $t\ne0$.
Write $D=(A/A)^2\cap(X/X)^2$, $d=|D|$. Let $P$ of size $s$
receive a fraction $\eta>0$ of the labels $(a-t)/x$. Use
$\lesssim$ for bounds allowing powers of $\log(2p)$. The first
[rectangular grid bound](paley-ratio-compression.md#a-rectangular-grid-for-repeated-affine-maps)
gives
$$
                      s\gtrsim\eta^2N^{5/3}d^{-1/6}.                  \tag{1}
$$
We will prove
$$
                      s\gtrsim\eta^{32/15}N^{61/40}.                  \tag{2}
$$

Set $B=AD$, $C=tD$, $V=DX$, $W=XV$. By the
[product size estimates](paley-ratio-compression.md#product-set-bookkeeping)
$|B|,|V|,|W|\asymp N$, $|C|=d$, $|CC|\ll d$,
$|AB|,|A^2 B|\ll N$, and $M=|X/A|\asymp N^2/d$ by applying the
same argument with $A^{-1}$. Define
$$
 f(u)=\mathbb E_{v\in V}1_P(u/v),\qquad
 g(u)=\mathbb E_{w\in W}1_P(u/w).
$$
Both are bounded by one and have sum $s$. For each $x\in X$,
$f(u)\ll g(xu)$ since $xV\subset W$. For each $j\in D$,
$f(j(a-t))$ counts at least the contribution from $jX\subset V$.
The map $(a,j)\mapsto(ja,jt)$ into $B\times C$ is injective. Thus
$$
                      H=\sum_{b\in B,c\in C} f(b-c)\gg\eta Nd.
$$

### Two uses of Cauchy–Schwarz

Set $r_E(z)=|\{(x,y)\in E\times E:x-y=z\}|$ and define
$$
 F(b,w)=\sum_{c\in C}f(b-c)1_B(w+c),\quad
 T(u,v)=\#\{b\in B:b-u,b-v\in C\}.
$$
Here and in the sums below $b$ ranges over $B$ and $w,u,v$ over
the field. Summing along columns,
$$
   \sum_{b,w}f(w)F(b,w)
     =\sum_{c\in C}\left(\sum_{b\in B}f(b-c)\right)^2\ge H^2/d .
$$
Cauchy–Schwarz with $\sum_{b,w} f(w)^2\le |B|s$ and expansion give
$$
 \frac{H^4}{|B|d^2s}\le \sum_{b,w}F(b,w)^2
       =\sum_{u,v} f(u)f(v)T(u,v)r_B(u-v).
$$
Counting pairs of triples differing by a translation gives
$\sum T^2=\sum_z r_B(z)r_C(z)^2\lesssim Nd^2$. Here we used
Hölder and $\sum_z r_E(z)^3\lesssim |E|^3$ for $E=B,C$
by the [difference tail](paley-ratio-compression.md#a-spectral-estimate-for-ordinary-differences)
with multiplier set $E$ itself. Its proof needs only bounded
doubling and $|E|\ll\sqrt p$. Therefore
$$
 \eta^8 N^5d^2\lesssim s^2\mathcal S,\qquad
 \mathcal S=\sum_{u,v}f(u)f(v)r_B(u-v)^2.                             \tag{3}
$$

### Every distinct slope in $X/A$

For a dyadic level $Q_l=\{z:l\le r_B(z)<2l\}$ each element of
$AQ_l$ has at least $l$ witnesses as a difference of elements of
$AB$. Hence $q=|AQ_l|\ll\min(N^2/l,N^3/l^3)$.
For every $\sigma\in X/A$ fix one representation $\sigma=x/a$.
A pair with $u-v\in Q_l$ gives the point $(a(u-v),xu)$ on
the line $y=\sigma z+xv$. The incidence recovers $u,v$ since the
slope identifies the chosen representation.

Use the weight $g$ on the second coordinate of the point and on
the intercept of the line. Together these dominate $f(u)f(v)$ up
to a fixed factor. Expand the two $g$ factors as independent
averages of indicators of dilates of $P$. Each resulting incidence
problem has $qs$ points and $Ms$ lines. Dividing
[Lewko's bound](https://arxiv.org/pdf/2609.27023#page=2) by $M$ gives
$$
 \sum_{u-v\in Q_l}f(u)f(v)
      \ll M^{-1/3}s^{4/3}q^{2/3}+s+sq/M+s^2q/p .
$$
Multiply by $4l^2$ and sum. Using $l^3q\ll N^3$,
$l^2q\ll N^{5/2}$ and $M\gg N$ gives
$$
 \mathcal S\lesssim N^{4/3}d^{1/3}s^{4/3}+N^2s+N^{5/2}s^2/p.
$$
Substitution into (3), using $p\ge N^2$, yields at least one of

| Lower bound on $s$ up to logarithms | Power on (1) in the geometric mean | Combined lower bound |
|---|---:|---|
| $\eta^{12/5}N^{11/10}d^{1/2}$ | $3/4$ | $\eta^{21/10}N^{61/40}$ |
| $\eta^{8/3}Nd^{2/3}$ | $4/5$ | $\eta^{32/15}N^{23/15}$ |
| $\eta^2 N^{9/8}d^{1/2}$ | $3/4$ | $\eta^2 N^{49/32}$ |

This proves (2). In the [one-row character argument](paley-ratio-compression.md#applying-the-bound-to-the-quadratic-character)
take $\eta\ge\Delta/2$, $s\ll\sqrt p\,\Delta^{-4}$. We obtain
$\Delta^{92/15}N^{61/40}\lesssim\sqrt p$. The same cyclic Fourier
expansion and partition into comparable lengths give a threshold
of $20/61+\epsilon$. The phase restriction on the second weight remains.

## Separating distinct triples and averaging the differences

Keeping the zero translation in the preceding estimate for
$\sum T^2$ loses information. Its contribution alone is $|B|d^2$.
We now improve (2) in the range needed for discrepancy to
$$
      s\gtrsim \eta^{36/17} N^{26/17}\qquad(\eta\ge N^{-1/20}).       \tag{4}
$$
Write $\rho=d/N$.

### An averaged difference estimate

Let $Y,J$ be nonzero multiplicative sets of bounded doubling,
$y=|Y|\ll\sqrt p$, $m=|JY|$ and $y^2m\ll p^2$. For $z\ne0$ put
$K_i(z)=\mathbb E_{j\in J} r_Y(z/j)^i$ for $i=1,2$. We need
$$
 \begin{aligned}
 |\{z\ne0: K_1(z)\ge u\}|&\ll y^4/(m u^3),\\
 \sum_{z\in E}K_2(z)&\ll y^2(y/m)^{1/6}|E|^{1/3}
                     \qquad(E\subseteq\mathbb F_p^\times).            \tag{5}
 \end{aligned}
$$
Here $u>0$. Put $U_0=Y/Y$, $V_0=(JY)^{-1}$. Their sizes are
$O(y),m$, with $|U_0^2|\ll y$ and $|V_0^2|\ll m$.
For the latter, let $D_0=(J/J)\cap(Y/Y)$. The usual product
injection gives $m|D_0|\ll |J|y$, and every fiber has size at
most $|D_0|$ by taking ratios. The injection applied to $J^2Y^2$
using the same $D_0$ gives $|J^2Y^2||D_0|\ll |J|y$.

Each witness $b-b'=z/j$ gives a hit of the line $u'=1+zv$ on
$V_0\times U_0$, namely $v=(jb')^{-1}$, $u'=b/b'$.
By the fiber bound its occupancy $k_z$ satisfies
$K_1(z)\ll(y/m)k_z$. Scale the coordinates independently by
$a\in V_0,b_0\in U_0$. The enlarged grid has $O(ym)$ points and
each line of the form $u'=(b_0z/a)v+b_0$ arises at most $m$
times, since the intercept fixes $b_0$ and $a$ then determines $z$.
For richness $l$ above a sufficiently large multiple of $1+ym/p$,
Lewko's estimate bounds the number of distinct rich lines by
$O((ym)^2/l^3+ym/l)$. Since $l\ll y\le m$ for lines that occur,
the first term suffices. Each original line has $m|U_0|$ copies,
so $|\{z:k_z\ge l\}|\ll ym^2/l^3$. At lower richness this follows
from $\sum_z k_z\ll ym$ since $(1+ym/p)^2\ll m$. This gives the
first bound in (5).

The ordinary rich-difference tail implies
$\sum_{r_Y(w)>R}r_Y(w)^2\ll y^3/R$. Split the square at $R$, using
the first part of (5) to sum the first moment over $E$. The result
is $O(Ry^{4/3}m^{-1/3}|E|^{2/3}+y^3/R)$. Optimizing in $R>0$
gives the second bound in (5) for nonempty $E$.

### Two savings from (5)

Removing the equal triples gives the identity
$$
  Q=\sum_{u,v} T(u,v)(T(u,v)-1)=\sum_{z\ne0}r_B(z)r_C(z)^2.
$$
For $Z_l=\{z\ne0:l\le r_B(z)<2l\}$ we have
$|AZ_l|\ll N^3/l^3$. Apply (5) with $Y=C,J=A,m\asymp N$.
Every dilation preserves the sum on the left when we move the
differences to their corresponding dilated sites. Thus
$$
 \sum_{z\in Z_l}r_C(z)^2
 \le\sum_{w\in AZ_l}\mathbb E_{a\in A}r_C(w/a)^2
 \ll d^2\rho^{1/6}N/l.
$$
Summing dyadically gives $Q\lesssim Nd^2\rho^{1/6}$.

For the other saving set
$$
 E_i=\sum_{u\ne v} f(u)f(v)r_B(u-v)^i,\qquad
 L_i(z)=\mathbb E_{x\in X} r_B(z/x)^i.
$$
Dilating both variables by $x$ and using $f(u)\ll g(xu)$ gives
$E_i\ll\sum_{u\ne v}g(u)g(v)L_i(u-v)$. Apply (5) with
$Y=AB,J=X$. Now $y\asymp N$, $m\asymp M\asymp N/\rho$
by the same product bounds, and $y^2m\ll N^4\le p^2$.
Since $L_i(z)\le K_i(az)$ for each $a\in A$, the $A$-dilate of
the level $\{z\ne0:L_i(z)\ge\lambda\}$ has size at most
$n_i(\lambda)=|\{z\ne0:K_i(z)\ge\lambda\}|$. By (5),
$$
 n_1(\lambda)\ll\min(N^2/\lambda,N^3\rho/\lambda^3),\qquad
 n_2(\lambda)\ll N^3\rho^{1/4}/\lambda^{3/2}.
$$
In particular
$$
 \int_0^\infty n_1(\lambda)^{2/3}\,d\lambda\ll N^{3/2}\rho^{1/6},
 \qquad
 \int_0^\infty n_2(\lambda)^{2/3}\,d\lambda\lesssim N^2\rho^{1/6}.
$$
Split the first integral at $\sqrt{N\rho}$. For the second, the
positive values lie between $1/|X|$ and $O(N^2)$, and the counting
function is constant below $1/|X|$. The integrals of $n_i$ are
at most $O(N^2)$ and $O(N^{5/2})$ respectively, by the first
moment and the ordinary difference tail.

Use the distinct-slope incidence estimate above for the levels of
$L_i$, now replacing $g$ on the enlarged grid by the average over
$XW$, whose size is still $O(N)$. Integrating in $\lambda$ gives
$$
 \begin{aligned}
 E_1&\lesssim N^{7/6}\rho^{1/2}s^{4/3}+Ns+(s/M+s^2/p)N^2,\\
 E_2&\lesssim N^{5/3}\rho^{1/2}s^{4/3}+N^2s+(s/M+s^2/p)N^{5/2}.
 \end{aligned}
$$

### Balancing the terms

In the expanded trace the terms with $u=v$ cost $O(N^2d)$,
since $\sum_u T(u,u)=|B|d$. Otherwise use
$T\le1+\sqrt{T(T-1)}$ and Cauchy–Schwarz. Thus
$$
                \eta^4N^3d^2/s\ll N^2d+E_1+\sqrt{E_2 Q}.
$$
We can take $d\ge N^{14/17}$ and $s\le N^{26/17}$, since otherwise
(1) or the size of $s$ proves (4). Also $s\gtrsim N^{7/5}$ by
(1) and the lower bound on $\eta$. Now $N^2d$ divided by the
left side is $O(N^{1/5+26/17-1-14/17})=o(1)$.
In the two $E_i$ estimates the secondary terms divided by the
first are, up to log factors, at most a constant times
$$
        N^{1/3}\rho^{-1/2}s^{-1/3}
             +N^{-7/6}\rho^{-1/2}s^{2/3}=o(1).
$$
This uses $\rho\ge N^{-3/17}$, $p\ge N^2$ and the displayed range
of $s$. Consequently
$$
 \eta^4N^3d^2/s\lesssim
      N^{7/6}\rho^{1/2}s^{4/3}+N^{4/3}d\rho^{1/3}s^{2/3}.
$$
The two alternatives give
$s\gtrsim\eta^{12/7}Nd^{9/14}$ or
$s\gtrsim\eta^{12/5}N^{6/5}d^{2/5}$. Combine each with (1), using
weight $27/34$ or $12/17$ respectively on (1). The results are
$\eta^{33/17}N^{26/17}$ and $\eta^{36/17}N^{26/17}$ up to logarithms,
proving (4). In the character application either the response
is below $2N^{-1/20}$ or $\Delta^{104/17}N^{26/17}\lesssim\sqrt p$.
This improves the progression threshold to $17/52+\epsilon$.

## A period or a smaller maximum atom

Use the [locator notation](paley-locator-exchange.md) with a fixed
density parameter $0<a<1/2$ and $ah\le t\le(1-a)h$. Let
$p^\beta\le h\le p^{1/5}$ for fixed $\beta>0$. We prove an
alternative valid independently at **each** allowed $z$. Write
$\nu$ for the law of $L_S(z)$, with either convention on
multiplicities. Then at least one of the following holds.

1. Both conventions give $\|\nu\|_\infty\ll_a(\log p)^3/h^{5/2}$.
2. There is a subgroup $K_z\le\mathbb F_p^\times$ with
   $$
              h^2/\log p\ll_a |K_z|\ll_a h^{5/2}.                    \tag{6}
   $$
   The distinct labels form a union of full cosets of $K_z$.
   The law counting multiplicities is within $O_a(p^{-10})$
   in total variation of a mixture of uniform laws on these cosets.

Either conclusion applies to every $t,C$ at that shift, and the
subgroup in the second conclusion is independent of $t,C$.

### Frequencies close to a constant phase

As in [the shift argument](paley-locator-shifts.md#from-individual-sites-to-subsets),
write $G=H\times\mathbb F_p^\times$, $v_x=(x,z-x)$ and
$m_\xi(E)=|E|^{-1}\sum_{x\in E}\xi(v_x)$ for $E\subset H$.
For characters on $G$ define
$$
 d_E(\xi)^2=\min_{|u|=1}\sum_{x\in E}|\xi(v_x)-u|^2
              =2|E|(1-|m_\xi(E)|),\qquad
 \Lambda_E=\{\xi:d_E(\xi)^2\le B\log p\}.
$$
Multiplying optimal phases gives the triangle inequality
$d_E(\xi\xi')\le d_E(\xi)+d_E(\xi')$. Also $\Lambda_E$ is symmetric
and contains the identity. For subsets of $E$ of density in
$[a/2,1-a/2]$, choose $B=B(a)$ sufficiently large that the
absolute Fourier coefficients of the joint product law outside
$\Lambda_E$ are at most $p^{-20}$, by (2) of the shift argument.
When $|H\setminus E|=o(h)$ the mean of any nontrivial pure
$H$-character is $o(1)$, so every prescribed first coordinate
has probability at least $1/(2h)$. Inversion and division give
the bound $2|\Lambda_E|/(p-1)+O(p^{-18})$ for the conditional
maximum atom. The uniform law on the support has no larger
maximum atom.

Set $k=\lfloor\sqrt h/(\log p)^2\rfloor$.
Every $\xi\in\Lambda_E^k$ satisfies
$d_E(\xi)^2\le Bk^2\log p\le Bh/(\log p)^3$.
Thus $|m_\xi(H)|\ge1-o(1)$ while $|H\setminus E|=o(h)$.
The [four-slot collision identity](paley-locator-exchange.md#eight-remaining-slots)
and Parseval give
$$
        \sum_\xi |m_\xi(H)|^8=(p-1)\pi(1)\ll p\log p/h^2.
$$
Consequently $|\Lambda_E^k|\le R$ with the same
$R=C_0 p\log p/h^2$ throughout, for sufficiently large fixed $C_0$.

### When the frequency set stops growing

For a symmetric subset $\Lambda$ of a finite group containing the
identity, either $\Lambda^k$ is the entire subgroup generated by
$\Lambda$ or $|\Lambda|\le3|\Lambda^k|/k$. Indeed in the second case
choose a shortest word reaching an element of length greater than
$k$. Its prefixes of lengths $0,3,6,\ldots\le k-1$ give disjoint
translates of $\Lambda$ inside $\Lambda^k$, since any overlap would
shorten a segment of length at least three.

If $|\Lambda_H|\le3R/k$, the first conclusion follows. Otherwise
start with $E=H$. We have $J=\Lambda_E^k$ a subgroup. By orthogonality
$$
 \Pr_{x,y\in E}(v_xv_y^{-1}\in J^\perp)
     = |J|^{-1}\sum_{\xi\in J}|m_\xi(E)|^2
     \ge1-O_a((\log p)^{-3}).
$$
Here $J^\perp$ is the common kernel. The largest coset probability
is at least this collision probability. Retain the sites in that
coset, removing $O_a(h/(\log p)^3)$ sites.

Now the characters in $J$ are exactly constant on the retained
points, so $J$ is contained in the next $\Lambda_E$. This still
has size greater than $3R/k$. Its $k$th power is again a subgroup.
If the subgroup is unchanged, all of $\Lambda_E=J$ is constant and
we stop. Otherwise its size at least doubles. There can be at most
$\log_2|G|$ strict increases. Even after this many steps the total
loss is $O_a(h/(\log p)^2)$, validating the bounds on $E$ used
above.

The projection of the final $J$ to the second character group is
injective. A nontrivial pure grid character cannot be constant on
more than half the grid. Hence
$$
 K_z=\{u:(1,u)\in J^\perp\},\qquad |K_z|=(p-1)/|J|,
$$
which satisfies (6) by $3R/k<|J|\le R$. The first projection of
$J^\perp$ is all of $H$ by the same size calculation.

Fix the part of the support outside $E$. The number of remaining
sites to choose is in the required density range. All joint products
on $E$ lie in a single coset of $J^\perp$ since each site vector
lies in a fixed coset. For every character in $J$ the Fourier
coefficient equals that of uniform measure on the resulting coset.
All other coefficients have absolute value at most $p^{-20}$.
Inversion bounds the pointwise error by $p^{-20}$, smaller than the
uniform atom $1/|J^\perp|$. Every point of the coset occurs.
Conditioning on the required first coordinate leaves one full
coset of $K_z$, with relative mass errors $O(p^{-18})$. Restoring
the fixed outside factors translates the coset. Taking the union
for distinct labels, or mixing with the actual probabilities for
support multiplicities, proves the second conclusion.

## Applying the alternative

Assume two label families of the same grid order $h$, with distinct
additive centers. For $h>p^{1/5}$ use the existing
[exchange estimate](paley-locator-exchange.md#returning-to-actual-supports).
Otherwise apply the alternative on each side.

If both laws have the coset description, the ordinary mean reduces,
up to $O_a(p^{-10})$, to means on pairs of complete cosets.
Their sizes are $\gg_a h^2/\log p$. Listing each coset as a geometric
progression gives a power saving for $h\ge p^{17/104+\epsilon}$
by the first theorem here. For identical grids and shifts the
subgroup is the same. The [common generator estimate](paley-ratio-compression.md)
then gives the condition $h\ge p^{5/32+\epsilon}$.

If at least one law satisfies the smaller atom bound in conclusion 1,
there is a stronger **operator** result for $h\ge p^{2/13+\epsilon}$.
To see this, orient the improved law as the column law and use
[the independent factor estimate](paley-locator-exchange.md#an-operator-bound-for-independent-factors).
Allow the four factors $U,V,W,Q$ to have sizes $m,m,n,q$. With
the norm divided by $m\sqrt{nq}$, the resulting estimate is
$$
 D_*^{4r}\ll_r \frac1m+
     \sqrt{\frac{p(\log(2p)+m^2/p)}{m^2q}},\qquad n^{2r}\ge p.
$$
Indeed there are $mq$ blocks, and at most $q$ representations of
each fixed quotient of column multipliers. Thus the denominator in
the overlap mean becomes $m^3q$ and the squared overlap bound has
prefactor $q$. The complete Gram moment still uses $n$. The same
convex decomposition applies to independent laws of the corresponding
maximum atom sizes.

Replace each law by its convolution with the four-swap multiplier
at bounded cost using (7) of the exchange argument. Take
$m,n\asymp_a h^2/\log p$ and $q\asymp_a h^{5/2}/(\log p)^3$
using the improved original law for $Q$. With $r=2$ the resulting
bound for the eighth power is
$$
 \ll_a\frac{\log p}{h^2}
      +\sqrt{\frac{p(\log p)^6}{h^{13/2}}+\frac{(\log p)^3}{h^{5/2}}}.
$$
This saves a power at the stated threshold. In particular this case
applies when $p-1$ has no divisor in the range (6).

The gap for arbitrary vertex weights below the cube-root threshold
on general shifted cosets persists in the periodic case. For
arbitrary sets the reversible exchanges themselves have no known
counterpart with a comparably dispersed multiplier.
