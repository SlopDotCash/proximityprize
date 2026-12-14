# Shifted geometric progressions below the cube-root threshold

Let $p$ be an odd prime, $\chi$ its quadratic character with
$\chi(0)=0$ and $e(x)=\exp(2\pi i x)$. Fix $\epsilon>0$.
For $g,h,\alpha,\gamma,t\in\mathbb F_p^\times$, let
$m\le\operatorname{ord}(g)$ and $n\le\operatorname{ord}(h)$.
Then for arbitrary $|u_i|\le1$ and real $\theta$,
$$
 \left|\frac1{mn}\sum_{0\le i<m,\ 0\le j<n}
      u_i e(j\theta)\chi(\alpha g^i-t-\gamma h^j)\right|
        \ll_\epsilon p^{-\delta}                                   \tag{1}
$$
for some $\delta(\epsilon)>0$ in either of these ranges.

| Generators | Sufficient minimum of $m,n$ |
|---|---:|
| Arbitrary prescribed $g,h$ | $p^{35/106+\epsilon}$ |
| Same prescribed generator $g=h$ | $p^{5/16+\epsilon}$ |

A [weighted rectangular trace](paley-rectangular-trace.md) further
improves the first threshold to $p^{17/52+\epsilon}$.

This covers **two full subgroup cosets at distinct additive centers**
with arbitrary weights on one and a multiplicative character on
the other. In the same-subgroup case choose a common generator.
In particular all weights can be one. The nonzero relative shift
and the condition on the second weight matter. These estimates
leave arbitrary rectangles and arbitrary weights on both sides open.

The [shifted Gram estimate](paley-shifted-energy.md) uses pairs
of rows, allowing arbitrary column weights. Even if the different
copies of the row set were disjoint, the identical copies in its
second moment would already cost order $N^3$ at balanced size $N$.
That argument cannot save a power below $p^{1/3}$ from its complete
moment bound alone. Here the column weight factors after a short
Fourier expansion, so we can work with one row at a time.

The key is to compare **two counts for the same set of popular
labels**. Few common multiplicative ratios force dispersion by
incidences on a rectangular grid. Many common ratios allow a
change of multipliers. This transfers the mass to ordinary
differences from one set, where a spectral argument forces
dispersion. The two estimates meet at an exponent strictly above
$3/2$ for the number of labels.

This is a written proof. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRatioCompression.lean)
checks the popular product count, transfer injection, simultaneous
ratio constraints and balancing arithmetic. The
[probe](../../../scripts/probes/probe_paley_ratio_compression.py)
checks finite instances of the amplifications and spectral identities.

## A concentration bound for shifted ratios

Fix $0<\beta<1/2$. Let $p^\beta\le N\le\sqrt p$, $A,X\subseteq\mathbb F_p^\times$ with
$|A|,|X|\asymp N$, $|AA|,|XX|\ll N$. All implied constants may
depend on these fixed size and doubling constants. Write
$\lesssim$ to also allow a fixed power of $\log(2p)$.
For product sets use $U^2=UU$. Put
$$
 U=A/A,\quad R=X/X,\quad D=U^2\cap(R/R),\quad d=|D|.
$$
Let $P$ of size $s$ receive a fraction $\eta>0$ of the ordered
pairs $(a,x)\in A\times X$ under $(a,x)\mapsto(a-t)/x$.
We claim
$$
 \begin{aligned}
 s&\gtrsim \eta^2 N^{5/3} d^{-1/6},\\
 s&\gtrsim \eta^{17/5} N^{3/5} d
             \quad\text{if }\eta\ge N^{-1/5},                    \tag{2}\\
 s&\gtrsim \eta^{11/5} N^{53/35}
             \quad\text{under the same condition.}
 \end{aligned}
$$
The last line follows by taking the sixth power of the first
inequality, multiplying by the second and taking a seventh root.
The important range is $\eta=p^{-o(1)}$ with $N$ polynomial
in $p$. When $d\asymp N$ the second line gives exponent $8/5$.
For $d=N^{o(1)}$ the first line gives $5/3-o(1)$.

### Product set bookkeeping

Fixed products and quotients of $A$ alone or $X$ alone have
size $O(N)$ by [Plünnecke–Ruzsa, Theorem 1.2](https://arxiv.org/pdf/1101.3507#page=2).
In particular
$$
                   |AX|\ll N^2/d,\qquad |D^2|\ll d.                \tag{3}
$$
Indeed fix one representation $a_c x_c=c$ per element of $AX$.
The map $(c,v)\mapsto(a_c v,x_c/v)$ is injective for $v\in D^2$
and both coordinate sets have size $O(N)$. Since $1\in D$ this
first gives $|AX|d\ll N^2$. The number of representations per
product is at most $d$ by taking ratios with the chosen one,
so $|AX|\gg N^2/d$, proving the other bound.

We will use the following consequence of
[Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2).
On a grid of area $M=O(p)$ the sum of cubed occupancies of affine
graphs of nonzero slope with at least two hits is $\lesssim M^2$.
For bounded occupancies count pairs of points. For larger $l$,
the number of $l$-rich graphs is $O(M^2/l^3+M/l)$ by absorption
in the incidence inequality. Here $l\le\sqrt M$, so summing the
dyadic ranges proves the assertion.

### A rectangular grid for repeated affine maps

Write $R_*=R\setminus\{1\}$ and
$$
 \ell(r)=\#\{(a,a')\in A^2_{\rm ord}: a=ra'+t(1-r)\},
 \qquad S=\sum_{r\in R_*}\ell(r),
$$
where $A^2_{\rm ord}$ denotes the Cartesian square. Intersections
between $(A-t)/x$ and $(A-t)/x'$ have size $\ell(x/x')$. Hence
the collision count of the original ratio labels is $O(N^2+NS)$,
including the case $t\in A$.

Amplify $r$ by $j,k\in A$. Set
$$
                  b=rj/k,\qquad z=j(1-r).
$$
The graph $y=bv+tz$ takes $ka'$ to $ja$ at every counted pair.
Let $\mu(b,z)$ count the triples $(r,j,k)$ with these parameters,
$r\in R_*$. We have $\sum\mu\ll N^3$ and
$$
 \sum\mu^2\ll N^2 T,\qquad
 T=\#\{(r,r')\in R_*\times R_*:
        r/r'\in D,\ (1-r)/(1-r')\in U\}.
$$
The second multipliers $j',k'$ are determined by the first two and
$r,r'$. The common intercept gives $(1-r)/(1-r')=j'/j$, then
the common slope gives $r/r'=(j'/j)(k/k')$.

To estimate $T$, group its pairs by $w=(1-r)/(1-r')\in U$.
The $q(w)$ corresponding points
$$
                 (v,u)=(1/r',r/r')\in R\times D
       \quad\text{satisfy}\quad u=(1-w)v+w .
$$
There are $O(N)$ points for $w=1$. For every other $w$, choose two
different points on the graph, in order. They and $(1,1)$ have
distinct abscissas and distinct ordinates. Multiply the first
coordinates by any $k\in R$ and the second by any $j\in D$. We get
an ordered collinear triple in $R^2\times D^2$ with first point
$(k,j)$. The triple recovers both multipliers, the points and the
slope $1-w$. By (3) the grid has area $O(Nd)$, so
$$
        Nd\sum_{w\ne1} q(w)(q(w)-1)\lesssim (Nd)^2.
$$
Cauchy–Schwarz, separating singletons, gives $T\lesssim N\sqrt d$.

Finally let $k(b,z)$ be the occupancy of the original graph on
$AA\times AA$. Since $t\ne0$ different parameters give different
graphs. The terms with $\ell(r)\le1$ cost $O(N)$ in $S$. For the
rest, Hölder and the grid estimate give
$$
 \begin{aligned}
 N^2 S
 &\ll N^3+\sum_{k(b,z)\ge2}\mu(b,z) k(b,z)\\
 &\lesssim N^3+
       \left(\sum_{k(b,z)\ge2}k(b,z)^3
              \cdot\sum\mu\cdot\sum\mu^2\right)^{1/3}\\
 &\lesssim N^3+N^3 T^{1/3}.
 \end{aligned}
$$
Thus $S\lesssim N^{4/3}d^{1/6}$. Cauchy–Schwarz on $P$ gives
$\eta^2N^4\ll s(N^2+NS)$, proving the first line of (2).

## A spectral estimate for ordinary differences

Let $J\subseteq\mathbb F_p^\times$ and $V\subseteq\mathbb F_p$,
$|J|\asymp N$, $|V|,|JV|,|J^2V|\ll N$. For any set $L$ of size
$l\ge N$,
$$
         \#\{(a,b)\in V\times V:a-b\in L\}
           \lesssim N^2\left(\frac{l}{N^{8/5}}\right)^{5/12}.        \tag{4}
$$
The argument uses a trace comparison related to
[Murphy, Rudnev, Shkredov and Shteinikov, Lemma 10](https://arxiv.org/pdf/1712.00410#page=9).
We give the proof because the mass on an arbitrary set $L$ is
important here.

For $W=V$ or $JV$ put $r_W(z)=\#\{(a,b)\in W\times W:a-b=z\}$.
We have
$$
           |\{z:r_W(z)\ge b\}|\ll \min(N^2/b,N^3/b^3).
$$
The first bound is immediate. For a set $Z$ of such differences use
points $JW\times Z$ and lines $y=x/j-w$, $j\in J,w\in W$.
There are at least $|J|b|Z|$ incidences, with all the lines distinct.
Since $N^2\le p$, the linear point term and the characteristic term
in Lewko's estimate are absorbed for $b$ above a fixed constant.
The remaining bound is $O(N^3/b^3+N/b)$, which suffices since
$b\ll N$. Use the first bound for smaller $b$.

Write $r=r_V$. We may symmetrize $L$, changing its size by at
most two as a factor, and assume $N\le l\le N^{8/5}$ since the
other case is trivial. Set
$$
 E=\sum_{z\in L}r(z),\quad \lambda=E/(2l),\quad
 P_0=\{z\in L:r(z)\ge\lambda\}.
$$
We can take $E>0$. On $V\times V$ form the symmetric matrices
$M_{xy}=1_{P_0}(x-y)$ and $B_{xy}=r(x-y)$. The latter is a Gram
matrix of translates of $1_V$. The top eigenvalue of $M$ is at
least $E/(2|V|)$ by the constant vector. A unit top eigenvector
can be taken nonnegative since taking coordinatewise absolute
values only increases the Rayleigh quotient. In an orthonormal
eigenbasis of $M$ every contribution to $\operatorname{tr}(M^2 B)$
is nonnegative. On the top vector use $B\ge\lambda M$ entrywise.
This proves
$$
                \operatorname{tr}(M^2 B)\gg E^4/(l N^3).
$$
On the other hand put $T(d,e)=|V\cap(V+d)\cap(V+e)|$.
Counting two triples differing by a common translation gives
$\sum_{d,e}T(d,e)^2=\sum_z r(z)^3\lesssim N^3$ by dyadic summation.
Expanding the trace around the middle vertex gives
$$
  \operatorname{tr}(M^2B)^2
     =\left(\sum_{d,e\in P_0}T(d,e)r(d-e)\right)^2
     \lesssim N^3\sum_{d,e\in P_0}r(d-e)^2.
$$

For a dyadic level $Q_b=\{z:b\le r(z)<2b\}$, multiplying the
witnesses by $j\in J$ gives
$|JQ_b|\ll\min(N^2/b,N^3/b^3)$ by the bound for $JV$.
Each $d-e\in Q_b$ with $d,e\in P_0$ gives $|J|$ incidences
between points $(1/j,e)$ and lines $y=d-wx$ with $w=j(d-e)$.
Each incidence recovers $j,d,e$. Dividing Lewko's bound by $|J|$,
the number of pairs is at most a constant times
$$
        N^{-1/3}l^{4/3}|JQ_b|^{2/3}
         +l+l|JQ_b|/N+l^2|JQ_b|/p .
$$
Multiply by $4b^2$ and sum. Use $b^2|JQ_b|\ll N^{5/2}$ by the
two bounds at $b=\sqrt N$, and $b^3|JQ_b|\ll N^3$. This gives
$$
 \sum_{d,e\in P_0}r(d-e)^2
 \lesssim N^{5/3}l^{4/3}+N^2 l+N^{5/2}l^2/p
 \ll N^{5/3}l^{4/3}.
$$
The last step uses $N\le l\le N^{8/5}$ and $N^2\le p$. Combining
both trace estimates yields $(E/N^2)^8\lesssim l^{10/3}N^{-16/3}$,
as required.

## Changing multipliers

Return to the labels $(a-t)/x$ in (2).
At least $\eta|A|/2$ rows $a$ have at least $\eta|X|/2$ good
choices of $x$. For each such row and every $j\in A$ write
$$
                     y=j(a-t)=\frac{a-t}{x}(jx).
$$
This expresses $y$ as a product in $P\cdot AX$ in at least
$\eta|X|/2$ ways since the second factor recovers $x$.
Thus all these $y$ lie in a set of size $O(sN/(\eta d))$ by (3).
At the same time they are differences on $V=AA\cup tA$.
The pairs $(ja,jt)$ recover $j,a$ because $t\ne0$.
Consequently at least a constant times $\eta N^2$ ordered pairs
of $V$ have differences in that small set.

Take $J=A$ in (4), using the product set bounds for $V,JV,J^2V$.
Enlarge the difference set to size $N$ if smaller. We obtain
$$
       \max\{N,CsN/(\eta d)\}\gtrsim\eta^{12/5}N^{8/5}.
$$
If the maximum is $N$, the estimate alone gives
$\eta\lesssim N^{-1/4}$. To handle the logarithmic loss precisely,
take $\eta\ge N^{-1/5}$ and $p$ sufficiently large with $N$ at
least a fixed positive power of $p$. The second term of the maximum
then supplies the second line of (2), completing the argument.

## Applying the bound to the quadratic character

Let $|I|\asymp N$ be arbitrary in $\mathbb F_p^\times$.
For $|v(i)|\le1$ set $F(z)=\mathbb E_{i\in I}v(i)\chi(z-i)$.
As in the [complete moment calculation](paley-shifted-energy.md#a-finite-estimate-for-the-character-matrix),
$$
              \sum_z |F(z)|^4\ll p/N^2+\sqrt p\ll\sqrt p
                    \qquad(N\ge p^{1/4}).
$$
Indeed tuples with all multiplicities even cost $O(p/N^2)$.
For the others apply the
[squarefree character bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean#L1196)
to the odd part and correct the omitted roots. Complex weights
contribute coefficients of absolute value at most one.

For any $|f(a,x)|\le1$, let $\Delta$ be the absolute mean of
$f(a,x)v(i)\chi(a-t-xi)$ over $A\times X\times I$.
It is at most the mean of $|F((a-t)/x)|$. If $\Delta>0$, the set
$P=\{|F|\ge\Delta/2\}$ receives mass at least $\Delta/2$ and has
size $O(\sqrt p\,\Delta^{-4})$. Either $\Delta<2N^{-1/5}$ or
(2) gives
$$
          \Delta^{31/5}N^{53/35}\lesssim\sqrt p.
$$
Thus $N\ge p^{35/106+\epsilon}$ gives a power saving.
For $d\asymp N$ use the second line of (2) to get
$\Delta^{37/5}N^{8/5}\lesssim\sqrt p$, giving $5/16+\epsilon$.
For $d=N^{o(1)}$ the first line gives $3/10+\epsilon$.

### Recovering the second progression

First take lengths comparable to $N$ in the above range.
Let $A$ be the first progression, $B$ the second, $X=B/B$ and
$I=B$. These meet the size and doubling assumptions, also when
indices wrap around. Each $b\in B$ has exactly $|I|$ representations
$b=xi$. Extend its weight by zero off $B$. The mean over $A,B$
then equals the mean over $A,X,I$ with this product weight,
multiplied by $|X|/|B|=O(1)$.

In exponents the extended weight is $1_{[0,n)}(k)e(k\theta)$
evaluated at the sum of the exponents in $x$ and $i/\gamma$.
Use the cyclic group of order $\operatorname{ord}(h)$ when that
order is at most $4n$, and otherwise the group of order $4n$.
In the latter case take signed exponents between $1-n$ and $n-1$
for $x$, so there is no mistaken wrap into the window.
The normalized discrete Fourier coefficients have absolute sum
$O(\log(2n))$ by summing the geometric-series bound
$\min(n,1/(2\|\theta-j/q\|))/q$ over frequencies modulo the chosen
order $q$, with the usual convention at zero distance. Each mode
factors between $x$ and $i$. The preceding estimate absorbs this
logarithm. For a common generator $D$ contains an interval of powers
of length $\gg N$, so $d\asymp N$.

Finally for unequal or larger lengths, partition both index ranges
into intervals of comparable length with scale
$N=\lfloor\min(m,n,\sqrt p)\rfloor$. Each interval can have length
between $N/2$ and $N$, changing initial scalars and multiplying the
phase by a constant. Reduce the fixed exponent margin if necessary.
Averaging the block estimates proves (1).

An arbitrary bounded column weight may have much larger Fourier
absolute sum. Also, at $t=0$ the pairs $(ja,jt)$ no longer recover
the multipliers. Neither extension follows from this proof.
