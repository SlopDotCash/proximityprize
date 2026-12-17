# Symplectic pencils and exceptional affine parameters

These are written deductions using the geometric inputs of [prescribed pencils](paley-prescribed-pencils.md)
(42fa8c8d5) and the incidence input of [projective surfaces](paley-projective-surfaces.md)
(bfc73b45d). All primes are odd. There are two gains and a limitation.

* On either ordered part of the source, the geometric Zariski closure for each smooth even branch tuple of size at least four is the full symplectic group. This gives higher trace moments and a bound for products of distinct columns.
* For arbitrary projective sets of sizes $m,n\ge p^\beta$, the number of bad maps in **all** of $\mathrm{PGL}_2$ is at most $p^{3/2+\xi}/\max(m,n)$ at a sufficiently small power threshold. This bounds the number of exceptional slope and shift pairs at a typical pole, with the identity excised.
* A block of $\lfloor p^{1/4}\rfloor$ identical columns survives every fixed stable-range mixed trace moment test at square-root accuracy in the model below. Neither argument proves arbitrary-set Paley discrepancy.

For a real matrix $M$ on $m$ rows and $b$ columns with entries bounded by one, write
$F(M)=\operatorname{tr}((M^\top M)^2)/(mb)^2$ and $\rho=\|M\|_{\rm op}/\sqrt{mb}$.
Then $\rho^4\le F(M)\le\rho^2$ by summing squared singular values. The signed discrepancy with bounded weights is at most $\rho$.

## From the level-two calculation to the Lie algebra

Use the partition, ordering and Tate lattice in [the collision calculation](paley-prescribed-pencils.md#why-the-moving-trace-is-irreducible).
Fix $N=2g+2\ge4$ distinct sites in one part. Write $q=2g$.
An interval of length $L\le(p+1)/2$ has at most $2L-3\le p-2$
distinct sums of unequal representatives, so at least three finite parameters
avoid collisions. The geometric group preserves the alternating pairing, since the cyclotomic character is geometrically trivial.
In the given basis modulo two put $J_{ij}=\mathbf1_{i\ne j}$, so $J^2=I$ over $\mathbb F_2$.
The selected inertia matrices are $\sigma_i=I+2A_i$ with
$$
 A_i\bmod 2=L_i=H_iJ,\qquad
 H_i=e_i e_i^\top+\sum_{\{a,b\}\in M_i}(e_a+e_b)(e_a+e_b)^\top .
$$
Each $M_i$ is a matching on strictly earlier indices. The displayed vectors in a single $H_i$
are mutually orthogonal for $J$, including self-pairings. Thus $L_i^2=0$.

Let $\mathfrak g$ be the Lie algebra over $\mathbb Q_2$ of the geometric Zariski closure.
It contains the integral elements
$$
 B_i=\tfrac14\log(\sigma_i^2)\equiv A_i+A_i^2\equiv L_i\pmod2.
$$
Indeed $\sigma_i^2=I+4(A_i+A_i^2)$, and all higher terms of the divided logarithm are even.
The limit of $(\sigma_i^{2\cdot 2^h}-I)/2^h$ is the logarithm. Substituting in each defining
polynomial of the closure and taking the linear term places this limit in its tangent space.

The $q$ matrices $B_i$ and their $\binom q2$ individual brackets are independent.
Reduce modulo two and multiply on the right by $J$. At stage $j$, $H_j$ has a new unit diagonal
entry at $j$. For $i<j$ the bracket gives
$$
 H_i J H_j + H_j J H_i \equiv e_i e_j^\top+e_j e_i^\top
       \quad\text{modulo matrices supported on }[1,j-1]^2.
$$
Indeed $H_iJe_j=e_i$, since each extra pair has two earlier endpoints. This proves independence
one stage at a time. The resulting dimension $q(q+1)/2$ is that of $\mathfrak{sp}_q$.
The symplectic group is connected, so the geometric closure is all of $\mathrm{Sp}_q$.
The same holds on the dual. No assumption of single collisions at every parameter is needed.

After the constant weight normalization in the pencil note
(over $\mathbb Q_2(\sqrt p)$ if necessary), Frobenius $U_t$ is symplectic.
For any fixed polynomial in power traces its smooth-parameter average equals the compact
$\mathrm{USp}(2g)$ average up to $O_{g,P}(p^{-1/2})$. In detail, a product of traces of powers is
a permutation trace on a tensor power, one cycle per factor. Apply the trace formula to that tensor
power with this commuting permutation inserted. The top term is its trace on symplectic invariants
since normalized arithmetic monodromy is also symplectic. The remaining term has the asserted bound
by the same tame Euler characteristic and weight argument as in the pencil note, with bounded tensor
rank and permutation eigenvalues roots of unity. In particular each positive symmetric power has
zero main trace, since the group is transitive on nonzero vectors and has no invariant homogeneous
polynomial of positive degree on one vector.

## Stable moments and products of columns

For weighted degree at most $2g$ (weight $j$ on the $j$th power trace), the compact moments of
$X_j=-\operatorname{tr}(U^j)$ equal those of independent
$\mathbf1_{2\mid j}+\sqrt j\,G_j$ with $G_j$ standard real normal.
Here is the invariant count behind this assertion. In tensor degree $2s\le2g$ the pair contractions
form a basis. Independence follows by testing on $s$ different symplectic basis pairs.
For spanning, diagonal torus invariance forces each basis pair to occur with balanced multiplicities.
On words using $s$ different pairs the values are therefore determined by the pairing of positions,
with signs fixed by the symplectic swaps. Subtract the matching linear combination. If a pair occurs
$k>1$ times on each side, rotate it with an unused pair using the same orthogonal $45$-degree
change on both halves of the symplectic basis. Terms using both pairs vanish by descending induction
on the number of used pairs. The two remaining contributions total $2^{1-k}$ times the old value,
forcing zero. Odd degree has no invariants by $-I$.
A permutation fixes a pairing by pairing equal-length cycles in one of $j$ alignments, or pairing
an even cycle internally across its diameter. The internal case reverses one pair and gives sign
$-1$, canceled by the minus in $X_j$. This is exactly the stated Gaussian moment rule.

Use $c_{t,y}(a)$ from the pencil note, including $c_{t,\infty}=1$, on all $m$ source sites.
For fixed $h\ge1$ let
$$
 W_h(t)=\sum_{|I|=h}
 \left(\frac1m\sum_a\prod_{y\in I}c_{t,y}(a)\right)^{2r},
 \qquad I\subseteq\mathbb P^1(\mathbb F_p).
$$
For every fixed positive integer $r$,
$$
 \boxed{\displaystyle \mathbb E_t W_h(t)\ll_{h,r}
 p^{(h-1)/2}+p^h m^{-r}.}                    \tag{1}
$$
For $h=2$, this recovers the bound on $2W_2=V_r$ in the pencil note.

To prove (1), use convexity to work on either partition piece, initially calling its size $m$.
Expand on $2r$ ordered sites. For their column products $z_y\in\{0,\pm1\}$ put $S=\sum z_y$,
$L=\sum z_y^2=p+O_r(1)$. The summand is the coefficient of $u^h$ in
$(1+u)^{(L+S)/2}(1-u)^{(L-S)/2}$. When some image multiplicity is odd, $S=O_r(\sqrt p)$.
Replacing $u$ by $v/\sqrt p$ and expanding the logarithm gives
$$
 p^{-h/2} [u^h]\prod_y(1+z_y u)
 =[v^h]\exp((S/\sqrt p)v-v^2/2)+O_{h,r}(p^{-1}).
$$
All-even images cost $O_r(p^h m^{-r})$ by pairing and the two-point fiber bound.
For $N$ odd-multiplicity original sites with $N\ge h+2$, away from $O_r(1)$ collisions
$S/\sqrt p=X_1+O_r(p^{-1/2})$ after deleting even sites. The Gaussian average of the displayed
coefficient vanishes for $h>0$. Thus its average costs $O_{h,r}(p^{-1/2})$, including the
non-even collision cases by the complete sum bound. At $N=h+1$ the coefficient
is odd in $X_1$ and has zero Haar average by central symmetry. If $N=2,h=1$
the complete quadratic sum including infinity is zero before deleting even sites.
For $N\le h$ there are at most $r+\lfloor h/2\rfloor$ distinct sampled sites.
The contribution of images with some odd multiplicity is therefore
$O_{h,r}(p^{h/2}m^{\lfloor h/2\rfloor-r})=O_{h,r}(p^h m^{-r})$ since $m\le p$.
This proves (1), and the
convexity weights $2^{2r-1}(m_i/m)^{2r}$ restore the full source.

For even $h$ this explicitly tests adaptive signs. On a $b$-column restriction let $K$ be its
column Gram matrix divided by $m$. For independent uniform labels $y_1,\dots,y_h$ sampled with
replacement, the mean squared response equals the average of the $h$th powers of the row Gram
entries normalized by $b$. It is at least $F^{h/2}$ by power means, where $F=\operatorname{tr}(K^2)/b^2$.
Repetitions cost at most $\binom h2/b$. Jensen on the distinct tuples, padded by zero, gives
$$
 \frac{h! W_h(t)}{b^h}\ge
       \left(F^{h/2}-\binom h2/b\right)_+^r.
$$
For $m\ge p^\beta$ take $r$ sufficiently large in (1). Markov then gives a power saving in $F$
for every $b\ge p^{(h-1)/(2h)+\epsilon}$ outside a power-saving fraction of parameters.
The exponent is **smallest at $h=2$**, then $1/4$, $3/8$, $5/12$ for $h=2,4,6$ respectively.

## A limitation even for mixed power traces

Here is a test of the precision required, in a probabilistic relaxation. It retains actual common
row and column signs across tuples, the Euler product relations for formal closed points and all
fixed **stable-range** mixed power trace estimates in expectation. It makes no assertion of a
field realization, a global functional equation or simultaneous concentration over a prescribed
finite list of parameters.

Take $m\le p/2$ distinct branch sites. Give each row its own zero at a different linear label
and set the infinity column to one. At $b=\lfloor p^{1/4}\rfloor$ other finite labels use
one common column of independent fair row signs. At all remaining finite labels use independent
fair signs per row and label. Give each closed point of degree $d>1$ independent fair signs per row
as well, independently of the linear labels. For a nonempty even tuple of **distinct** rows take
the product $z_P$ of its signs at each point, and define
$$
 Z_j=p^{-j/2}\sum_{d\mid j} d\sum_{\deg P=d} z_P^{j/d}.
$$
Use the usual projective point counts. These are the formal normalized extension sums from
[the pencil Euler product](paley-pencil-moments.md#proof-of-the-moment-theorem).
The block has $F=1$ with arbitrary adaptive signings allowed. For each fixed tuple of $N$ rows,
$$
 \mathbb E(p Z_1^2)=p+1-N+b(b-1).
$$
Thus subtracting the exact diagonal still leaves order $\sqrt p$. Nevertheless **every fixed
polynomial** in these $Z_j$ has the same Gaussian expectation as above up to $O_{P,N}(p^{-1/2})$.

Indeed the degree-$j$ contribution for $j>1$ is a normalized sum of independent signs with
variance $j+O_j(p^{-j/2})$ by counting proper subfields. For degree one the repeated sign
has coefficient $b/\sqrt p$, so its variance changes by $O(p^{-1/2})$, and infinity costs
$p^{-1/2}$. In each centered sum the sum of fourth powers of coefficients is $O_{j,N}(p^{-1})$.
In a fixed even moment, pairings give the Gaussian moment up to terms with at least four
occurrences of some index, bounded by that fourth-power sum times a constant using bounded
variance. Odd centered moments vanish. The degree groups are independent. Among proper divisors
the even powers give the deterministic $\mathbf1_{2\mid j}+O_{j,N}(p^{-1/2})$ from the
degree $j/2$ term and smaller terms together. Odd powers of proper-divisor signs have bounded
fixed norms before the factor $p^{-(j-d)/2}$ on their normalized sum. Hölder now proves the claim.

In particular when the polynomial has weighted degree at most $N-2$, these are the same
estimates as full symplectic monodromy supplies. For the stronger assertion of
**exact matching by a distribution on common symplectic spectra**, restrict the
cutoff to $g$ or retain only the variables $j\le g$. Fix this cutoff and $N$. Take the vector
$R$ of all nonconstant monomials up to the cutoff in $X_j$, centered under Haar measure.
Its Haar covariance $C$ is invertible. Indeed a linear combination vanishing almost everywhere
vanishes on the entire compact group by continuity. On a maximal torus the first $g$
traces are independent polynomial coordinates on an open set by the Vandermonde Jacobian of
power sums in $2\cos\theta_i$ and triangular Chebyshev substitution. If $\Delta$ is the vector of model
moment shifts, Haar density $1+\Delta^\top C^{-1}R$ is positive for sufficiently large $p$
by compactness and realizes the shifts exactly. This last matching is for each tuple separately.
It does not couple spectra on different tuples. The restriction matters. At
$p=17,N=6,b=2$, Newton's identities and reciprocity give
$X_1^4+3X_1^2X_2+2X_1X_3-6X_1^2=0$ on $\mathrm{USp}(4)$.
The model expectation is $(536+3\cdot12\cdot14+2\cdot14-6\cdot17\cdot14)/17^2=-360/289$.
Thus exact matching can fail even at weighted degree $2g$.

Replacing the block size at a single uniformly
sampled parameter out of $p+1$ by $\lfloor\sqrt p\rfloor$ still costs only $O_{P,N}(p^{-1})$
in mixed moments, since every fixed normalized moment there stays bounded.

## Counting all projectivities by fixing one incidence

Let $X,Y$ be arbitrary projective sets of sizes $m,n\ge p^\beta$, with $\beta>0$ fixed.
For each $\xi>0$ there is $a>0$ such that for sufficiently large $p$,
$$
 \#\{T\in\mathrm{PGL}_2(\mathbb F_p): F((P(x,T(y)))_{X,Y})\ge p^{-a}\}
          \le p^{3/2+\xi}/\max(m,n).                                  \tag{2}
$$
Use the projective character $P$ of the surface note. This improves the count obtained by
summing its surface estimate over $p$ trace-determinant levels. On any one bounded-degree
surface the original theorem remains stronger.

First, for any $U$ of size $M$ the number of maps with at least $\lambda n$ hits in $U$ is
$$
                 \ll M^3/(\lambda^4 n)                                \tag{3}
$$
when $\lambda n$ is sufficiently large and $M=o(\lambda p)$. We can assume $M\ge\lambda n$.
Pin one hit $T(y)=z$ in $Y\times U$ and send $y,z$ separately to infinity. The remaining maps
are affine and distinct. The grid of remaining inputs and outputs has at most $nM$ points.
For $R$ such maps the [surface incidence bound (2)](paley-projective-surfaces.md#incidences-and-exceptional-pairs)
on the affine plane of maps gives
$$
 R(\lambda n-1)\ll(nMR)^{2/3}+nM+R+nMR/p .
$$
Absorbing the last two terms gives $R\ll M^2/(\lambda^3 n)+M/\lambda$.
There are $nM$ pins and at least $\lambda n$ pins per map. This proves (3).

Here are details of the [Gram covering argument](paley-involution-poles.md#how-many-involutions-can-have-high-discrepancy)
needed to use (3). Work in real $L^2(X)$ with probability normalization and $e_z=P(\cdot,z)$.
For $k=\lceil 1/\beta\rceil$ the complete tuple estimate gives
$\sum_{u,w}|\langle e_u,e_w\rangle|^{2k}\ll_k p$.
If $F\ge\delta$, one column $e_{T(y_0)}$ has average squared correlation at least $\delta$
with the columns. Choose $h_y=\langle e_{T(y_0)},e_{T(y)}\rangle$.
Then $v_T=n^{-1}\sum_y h_y e_{T(y)}$ has norm in $[\delta,1]$ and average absolute
correlation with its columns at least $\delta^2$.

Write $S_t(v)=\{z:|\langle e_z,v\rangle|\ge t\}$. Orienting its vectors toward $v$ and
squaring their sum gives at least $t^2|S_t|^2/2$ ordered pairs with absolute correlation
at least $t^2/2$. Thus $|S_t|\ll_k\sqrt p\, t^{-2k-1}$.
Start at $t_0=\delta^2/2$ where $|S_{t_0}|\ge t_0 n$ and use $t_{i+1}=t_i^2/4$.
For some $i<J$ the next size is at most $p^{2/J}$ times the present size, since the universe
has only $p+1$ labels. Group by $i$ and dyadic $M\le |S_t|<2M$, writing $t=t_i$, $s=t_{i+1}$.

For one label $u$, among centers with $u\in S_t(v_T)$ take a maximal subfamily with pairwise
absolute inner products below $t^2/2$. Orienting toward $e_u$ bounds its cardinality by $2/t^2$
by Cauchy. Every such $T$ therefore has $|\langle v_T,v_R\rangle|\ge 2s$ for a chosen $R$,
so $T(Y)$ has at least $sn$ hits in $S_s(v_R)$ of size at most $2p^{2/J}M$.
By (3) each $u$ belongs to at most $O(t^{-2}s^{-4}p^{6/J}M^3/n)$ such sets $S_t$.
Count the high-correlation ordered pairs inside them. There are $O_k(pt^{-4k})$ available
pairs and each occurs at most as often as its first label. Dividing by $t^2M^2/2$ gives
$$
 \#\text{maps in group}\ll_k
 p^{1+6/J}t^{-4k-4}s^{-4}M/n
 \ll_k p^{3/2+6/J} t^{-6k-5}s^{-4}/n .
$$
For example, take $J> 24/\min(1,\xi)$ and $0<c<\min(\beta,1,\xi)/(100(k+2))$.
With $\delta=p^{-a}$ and $a=c/2^{J+2}$ all thresholds through $J$ exceed $p^{-c}$.
Thus $sn$ grows, $2p^{2/J}M=o(sp)$, and summing $O(J\log p)$ groups costs less than the
available slack. Taking inverse maps and transposing preserves $F$ by projective covariance,
giving (2).

For a finite pole $r$ write $g_r(x)=1/(x-r)$. Excluding $(\ell,s)=(1,0)$, the conjugate
$g_r^{-1}(\ell g_r+s)$ fixes $r$ and determines $(\ell,s)$ once $r$ is fixed.
It has at most two fixed points. Thus summed over all poles, the number of exceptional
$(\ell,s)$, $\ell\ne0$, is at most twice (2). Omitted poles amount to deleting rows or columns
with the original normalization, which cannot increase the fourth trace. The threshold is $F\ge p^{-a}$,
so the count also covers signed discrepancy at least $p^{-a/4}$. For $0<\eta<\beta$,
using $\xi=\eta/2$, outside $O(p^{1-\eta/2})$ poles there are at most
$p^{1/2+\eta}/\max(m,n)$ exceptional pairs per pole. This covers **all slopes together**.
At the identity the same map occurs at every pole and the matrix is the original one up to
vertex signs. In the sparse range even a single exceptional map is affordable.

## Checks and remaining target

Run `python3 -B scripts/probes/probe_paley_surface_transfer.py` from the repository root.
The [probe](../../../scripts/probes/probe_paley_surface_transfer.py) checks the binary Lie ranks
for all 2,089 triangular matching systems through dimension six and consecutive examples through
24. It expands ordered Gram numerators on six sites with repetitions and collisions for all three
denominator types at $p=7,11,17$. At $17$ the ordered numerators are $454800,425424,438528$
respectively. It independently enumerates projectivities and all pinned affine counts. At $17$
the histogram by number of hits is $(96,960,1920,1600,320)$ on 4,896 maps. It checks even first-trace
moments through order eight up to $p=10007$. Randomizing the fixed sign
at infinity preserves these even moments by symmetry. Mixed extension
traces are outside the probe. The asymptotic arguments are written mathematics.

The next useful input would correlate the errors **across branch tuples** using the actual field
labels, or bound the exceptional map at the identity directly. Improving the $O(p^{-1/2})$
normalized mixed moment error to $O(p^{-1/2-\gamma})$ for the averaged diagonal-subtracted
second trace would move the partner exponent to $1/4-\gamma/2$ if the other errors are negligible.
No such estimate is proved here.
