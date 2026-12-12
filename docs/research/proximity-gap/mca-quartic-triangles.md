# Two triangles decide the seven-error case at length 32

Let $q$ be the size of a finite field containing a smooth domain of
length 32, with $B=\lfloor q/2^{128}\rfloor=8$. Consider dimension
16. At seven errors the spike gives eight bad scalars. To prove
that the first failure is eight, it suffices to exclude nine such
scalars at seven errors. At eight errors the two-head construction
gives eighteen. This note treats the exclusion by a written reduction
and an [exhaustive integer calculation](../../../scripts/probes/probe_mca_quartic_triangles.cpp).
It is not an end-to-end Lean proof.

## Why compare two triangles?

A single triangle of intersecting supports gives a pencil of quartics
with three full fibers. Even a fourth full fiber is possible, as the
map $X\mapsto X^4$ shows. The extra information here is how a second
triangle changes that pencil. It replaces precisely one root of each
of two defining quartics. At the same time two of the three sites
on a fourth fiber must stay put. This couples two tests on a grid of
32 sites without searching over field labels. The ingredient added
here to the [degree-one calculation](apolar-degree-one.md#the-exceptional-length-32)
is this simultaneous constraint. No priority claim about quartic
pencils or cyclotomic sieving in general is intended.

## 1. Two triangles sharing one edge

Scale the domain to $\mu_{32}$. Use the
[degree-two cover argument](mca-double-cover.md). In a putative
nine-label example the short support $S$ has size six and each of
the other eight supports has size seven. Every used site occurs
twice. The six neighbours of $S$ each use one distinct site $d_I$
of $S$ and no two of them have more than one site in common.
Write $I$ for such a neighbour's **six** sites off $S$.

In the simple graph on these six neighbours join intersecting pairs.
Of the $6\cdot6$ incidences off $S$, at most $2\cdot7$ go to the
remaining two vertices. Thus the sum of internal degrees is at
least 22. Choose a vertex of degree $d\ge4$. If each edge from
this vertex has at most one common neighbour, its $d$ neighbours
have degrees at most $7-d$, by the union bound on six vertices.
The total degree is at most
$$
                  d+d(7-d)+5(5-d)\le21
$$
for $d=4,5$. Therefore some edge $AB$ belongs to two triangles,
with third vertices $C,D$. This is an existence statement about
one edge. [Lean checks this step](../../../ArkLib/Research/ProximityGap/Frontier/McaAdjacentTriangles.lean) from the degree sum.

## 2. Two relations on seventeen sites

Use the moment columns $v_j(x)=(1,x,\ldots,x^{j-1})$ as parity
checks, with the standard nonzero site rescaling incorporated into
the error weights. At $j=16$ they check dimension 16, since the
sum of $x^m$ on $\mu_{32}$ vanishes for $1\le m\le31$ and we
may rescale the columns by $x$. Each support carries nonzero weights
at all its sites. The nine resulting syndromes represent distinct
points on one projective line.

Write $r,a,b$ for the sites shared by $AB,AC,BC$. They are distinct
and off $S$. Denote by $P,Q,R$ the monic quartic locators of the
sets left in $A,B,C$ respectively on removing those sites. Their
root sets are disjoint. Below a letter denoting a locator also
denotes its root set when used in a set operation.

Take the dependence among the three syndromes for $S,A,C$,
using the full supports before deleting $S$. All three coefficients
are nonzero. The union of the supports is
$$
 J_P=K\cup P,\qquad K=S\cup\{r,a,b\}\cup R,
$$
with $|K|=13$, $|J_P|=17$. The relation has nonzero weight on
every private site of $C$ and every site belonging only to $S$.
Likewise use $S,B,C$ to get a relation on $J_Q=K\cup Q$.
Write $u,v$ for the two weight functions. In particular
$$
 \sum_{x\in J_P}u(x)F(x)=\sum_{x\in J_Q}v(x)F(x)=0
                  \qquad(\deg F\le15).
$$

## 3. The fourth fiber remembers the short support

The weights $u,v$ on $R$ are nonzero and proportional, since only
$C$ contributes there in either relation. On
$$
                        T=S\setminus\{d_A,d_B,d_C\}
$$
the same holds with possibly a different proportionality constant,
since only $S$ contributes. Thus for any distinct $x,y$ both in
$R$ or both in $T$ one has $u(x)v(y)=u(y)v(x)$.

Put $H(X)=\prod_{z\in K\setminus\{x,y\}}(X-z)$. Test the first
relation with $HP$ and the second with $HQ$, both of degree
$11+4=15$. This gives
$$
\begin{aligned}
 u(x)H(x)P(x)+u(y)H(y)P(y)&=0,\\
 v(x)H(x)Q(x)+v(y)H(y)Q(y)&=0.
\end{aligned}
$$
Multiply the first by $v(y)Q(y)$ and the second by $u(y)P(y)$.
Subtract and cancel $u(x)v(y)H(x)\ne0$. The result is
$P(x)Q(y)=P(y)Q(x)$. Thus $P/Q$ is constant on the four sites
of $R$ and also constant on the three sites of $T$. Neither set
meets $P$ or $Q$. [Lean checks the ratio identity](../../../ArkLib/Research/ProximityGap/Frontier/McaQuarticFibers.lean)
from the two moment relations and proportional weights. The two values are distinct, since a nonzero
polynomial of degree at most four cannot vanish on seven sites.

Apply the argument to $A,B,D$, giving $P',Q',R',T'$. Each of $P,Q$
has one root replaced to obtain $P',Q'$ respectively. The new
roots are $a,b$, since the deleted roots become the sites shared
with $D$. The other incidence conditions give
$$
\begin{gathered}
 |P\cap P'|=|Q\cap Q'|=3,\qquad P\cap Q'=Q\cap P'=\varnothing,\\
 (P'\cup Q')\cap(R\cup T)=(P\cup Q)\cap(R'\cup T')=\varnothing,\\
                              |T\cap T'|=2.
\end{gathered}
$$
The last equality uses the four different sites of $S$ assigned
to $A,B,C,D$. It is essential to retain the sites of the fourth
fiber even after using it to filter quartics.

## 4. A necessary equality test for every characteristic at budget eight

Represent each site by its exponent modulo 32. For a fixed disjoint
pair $P,Q$, form a graph on the 24 remaining sites. For two sites
$i,j$ form, in $\mathbb Z[\zeta]=\mathbb Z[Z]/(Z^{16}+1)$,
$$
 \Delta=P(\zeta^i)Q(\zeta^j)-P(\zeta^j)Q(\zeta^i).
$$
Every root in the locators is interpreted with the same primitive
root $\zeta$. If the ratio values agree in characteristic $p$, the
map sending $\zeta$ to the supplied primitive root annihilates
$\Delta$. Its integer norm must vanish modulo $p$, since multiplication
by $\Delta$ on the reduced ring cannot be invertible. Keep the edge
if $\Delta=0$ or if **any** odd prime divisor $p$ of this norm has
a positive power $q$ with $8\cdot2^{128}\le q<9\cdot2^{128}$ and
$q\equiv1\bmod32$. The two necessary cliques are $R$ of size four
and $T$ of size three, with no shared vertex. Different edges may
pass for different primes or different primitive roots. This deliberate
relaxation can only add rows to the search.

Compute the norm by writing $f(Z)=u(Z^2)+Zv(Z^2)$ and replacing it
by $u(Y)^2-Yv(Y)^2$ modulo $Y^{N/2}+1$, starting at $N=16$.
Each step is multiplication by the conjugate under $Z\mapsto-Z$.
At $N=2$ the form is $s+tZ$. The program checks on every comparison
that either one coefficient vanishes or $s=\pm t$. Thus the odd
prime divisors of $s^2+t^2$ are those of the nonzero coefficient,
unless both are zero. The coefficient absolute sums are at most
$2^4$ for locator values, $2^9$ for the difference and
$2^{18},2^{36},2^{72}$ after successive steps. These bounds also
apply to the absolute sums of all intermediate product terms in
each step. The last multiplication uses signed 128-bit integers.

After removing powers of two the program checks the remaining
integer is below $2^{42}$. A sieve through $2^{22}$ and trial
division therefore suffice. For each candidate prime it multiplies
until the power first reaches $8\cdot2^{128}$. Keeping a high limb
and a low limb in base $2^{128}$ gives an exact budget test. The
high limb before the last multiplication is at most seven. The
prime is below $2^{42}$, so the updated high limb fits in 64 bits.
No assumption on the size of the characteristic follows from the
size of the field alone.

## 5. Enumeration

The transformations $i\mapsto ui+v$ with $u$ odd preserve the
norm test. A translation rescales each term by the same root of
unity and the multiplier acts by a cyclotomic automorphism. Thus
it suffices to choose one $P$ per orbit, retaining all disjoint $Q$.
Keep **every** pair of disjoint cliques of sizes four and three in
the necessary graph. When matching two rows, try all 512
transformations on the second row, so the two normalizations are
independent. Check exactly the three lines of set relations in
section 3.

Run from the repository root with assertions enabled.

~~~sh
c++ -std=c++17 -O3 scripts/probes/probe_mca_quartic_triangles.cpp -o /tmp/triangles
/tmp/triangles
~~~

The direct run produced the following counts. Paired rows here
retain multiplicities from the choices of transformed rows.

| Test | Count |
|---|---:|
| Quartic root sets | 35,960 |
| Representatives for the first quartic | 100 |
| Disjoint ordered pairs after this normalization | 2,047,500 |
| Norm comparisons | 565,110,000 |
| Largest odd part tested | 20,021,732,447 |
| Rows $(P,Q,R,T)$ | 3,746 |
| Pairs passing the one-root changes and cross exclusions | 4,224 |
| Also satisfying disjointness from the other pair's $R,T$ | 64 |
| Also satisfying $|T\cap T'|=2$ | **0** |

No pair of adjacent triangles can satisfy these necessary conditions.
Thus nine bad scalars at seven errors are impossible. The maximum
is **eight** at seven errors and first failure is **eight errors**
at budget eight. This removes the last exception in the
[four-rate formula through budget nine](sixteen-mca-cubics.md#extending-the-budget-range).
The exclusion uses size 32 in the norm and support calculations. It
does not decide the predecessor at length $2^{30}$.
