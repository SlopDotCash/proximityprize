# Arbitrary rows against a geometric progression with both weights adaptive

Let $p$ be an odd prime. Let $g$ run over generators of
$\mathbb F_p^\times$ or over generators of its subgroup of
squares. Denote the group order by $m$. Let $\chi$ be the
quadratic character, with $\chi(0)=0$.

**Written theorem.** Fix $\epsilon>0$. Outside an
$O_\epsilon(p^{-\delta})$ fraction of the generators, for
some $\delta=\delta(\epsilon)>0$, the following holds
simultaneously for every set $A\subseteq\mathbb F_p$ of size
$M$, integer $N\le m$, $b\ne0$ and $c\in\mathbb F_p$:
$$
 \boxed{\quad
 M,N\ge p^\epsilon,\quad MN\ge p^{1/4+\epsilon}
 \quad\Longrightarrow\quad
 \frac{\|(\chi(x-c-bg^j))_{x\in A,\ 0\le j<N}\|_{\rm op}}{\sqrt{MN}}
                     \ll_\epsilon p^{-\delta}.
 \quad}                                                             \tag{1}
$$
In particular both vertex weights may be arbitrary complex
numbers of modulus at most one, chosen after seeing the
generator, the other set and the length. For equal lengths
$p^{1/8+\epsilon}$ suffices. The row set may itself be a
progression with any base. The dependence on the generator
is confined to a single side.

The [earlier arbitrary-partner argument](paley-arbitrary-partner-arcs.md)
allows arbitrary polynomial sizes for certain column weights.
Here we allow all the weights using an additional moment with
two independent row variables. The [Gram estimate](paley-geometric-gram.md)
bounds the total mass of correlated row pairs in short
windows. We must extract many different parameters from a
single rectangle with large norm. The obstruction is repeated
representations of row ratios as short powers in different
bases. We first exclude concentrated rows, then count walks
whose steps have different prime denominators.

## Reduction to fixed sizes and short windows

Replace $x$ by $(x-c)/b$ to assume $c=0,b=1$. Write
$C_g(x,y)=N^{-1}\sum_{j<N}\chi((x-g^j)(y-g^j))$ with
$j\ge0$. Fix $0<\lambda<\min(\epsilon/10,1/100)$.
It suffices to prove the bound for fixed sizes with
$$
           M,N\ge p^\lambda,\qquad
           p^{1/4+\lambda}\le MN\le p^{1/4+2\lambda}.                \tag{2}
$$
Indeed choose dyadic block sizes at most the desired sizes,
starting just above $p^\lambda$ and doubling one available
side at a time until their product reaches $p^{1/4+\lambda}$.
The hypotheses of (1) ensure enough room. Union over the
$O((\log p)^2)$ size choices. Partition longer arcs into
consecutive blocks and larger row sets into arbitrary blocks.
Pad the last parts to full size for the norm bound. The
arc start is absorbed into $b$. Cauchy–Schwarz over row and
column blocks costs at most a factor two in normalized norm.

Take a fixed $0<\eta<\lambda/20$ and set
$$
 H=\lfloor p^\eta\rfloor,\quad r=\lceil2/\eta\rceil,\quad
 \tau=H^{-1/(100r)},\qquad D=\lfloor N/H^2\rfloor .
$$
In particular $D$ grows polynomially, $2DN<m$, and for
$K_u(x,y)=H^{-1}\sum_{j<H}\chi((x-u^j)(y-u^j))$,
[the two moment bounds](paley-geometric-gram.md) give
$$
 \begin{aligned}
  \sum_{\operatorname{ord}(u)\ge H}\ \sum_{x\ne y}|K_u(x,y)|^{2r}
                       &\ll_r p^{3/2}H,\\
  \sum_{u,x\ne0}|K_u(x,ux)|^{2r}&\ll_r pH .
 \end{aligned}                                                      \tag{3}
$$
For $1\le d\le D$, averaging all length-$H$ windows of
stride $d$ with starts $0\le h<N$ gives
$$
 \left|C_g(x,y)-\frac1N\sum_{h<N} K_{g^d}(xg^{-h},yg^{-h})\right|
                           \le 2Hd/N=O(H^{-1}).                     \tag{4}
$$
For each inner position $j$ the window average just translates
the original interval by $dj$. The common scaling of the two
differences contributes a square. The error is $o(\tau^2)$.

## Excluding clusters of correlated rows

Except for at most $p^{1+o(1)}H\tau^{-4r}/N$ generators we have
$$
           |C_g(x,g^dx)|\le\tau^2/2
             \quad(x\ne0,\ 1\le d\le D).                            \tag{5}
$$
For each exception choose one witness $x_g,d_g$. For brevity
write $x,d$ at $g$ and $x',d'$ at $g'$. Each witness gives
$N$ labels $(g^d,xg^{-h})$. We claim their total squared
multiplicity is at most $S_0 Np^{o(1)}$ for $S_0$ witnesses.

Fix a witness. A partner with any matching labels satisfies
$g^d=g'^{d'}$. Differences $(v,w)$ between matching starts
have $g^v=g'^w$, hence $d'v=dw$ modulo $m$ and therefore
over the integers by $2DN<m$. The lattice
$$
       \{(v,w)\in\mathbb Z^2:d'v=dw,\ g^v=g'^w\}
$$
contains $(d,d')$, even when there is only one match. Its
positive generator $(a,b)$ has $a\mid d$, $b\mid d'$ and
$g^a=g'^b$. Given $a,b$, $d'=bd/a$ is fixed and there are
at most $\gcd(b,m)$ choices of $g'$ by cyclicity. For each
partner all matching starts lie in one lattice coset, giving
at most $1+N/b$ matches. Thus the contribution per fixed
witness is bounded by
$$
       \sum_{a\mid d}\sum_{b\le D}\gcd(b,m)(1+N/b)
                          \le Np^{o(1)} .
$$
For the last inequality sum first over divisors of $m$
dividing $b$ and use the divisor bound and $D\le N$.
This proves the multiplicity claim. By (4) and Jensen the
labels contribute $\gg_r S_0 N\tau^{2r}$ to the sum of
$|K_u(x,ux)|^r$ with multiplicities. Cauchy–Schwarz with
(3) gives the stated estimate for $S_0$.

Suppose henceforth (5) holds but the normalized operator
norm exceeds $2\tau$. A unit column vector has inner
product of modulus at least $\tau$ with the normalized
rows $N^{-1/2}(\chi(x-g^j))_{j<N}$ at
$s=\lfloor\tau^2 M\rfloor$ distinct **nonzero** labels.
Indeed the sum of squared responses exceeds $4\tau^2 M$
and each is at most one. Choose such a set $B_g$ for each
remaining bad generator.

Any $D$ successive elements of any nonzero $g$-orbit
contain $O(\tau^{-2})$ selected labels. If there are $l$,
the corresponding Gram matrix has norm at least $l\tau^2$
by the responses and at most $1+(l-1)\tau^2/2$ by (5).
Consequently every interval of $O(N)$ powers in such an
orbit contains at most
$$
                             O(L),\qquad L=H^2\tau^{-2}               \tag{6}
$$
selected labels. Aligning the phases of all the selected
responses gives $\sum_{x,y\in B_g}|C_g(x,y)|\ge s^2\tau^2$.
The row diagonal costs at most $s=o(s^2\tau^2)$.

## A bound for many different prime denominators

Let $\mathcal Q$ be the primes in $[D/2,D]$ coprime to $m$.
Their number $P$ is $D p^{o(1)}$ by the prime number theorem,
since $m$ has $O(\log p)$ distinct prime factors. For each
remaining bad $g$ and $\ell\in\mathcal Q$ put
$$
 E_\ell(g)=\#\{(x,y)\in B_g^2:x/y=g^{t/\ell}
                     \text{ for some integer } |t|\le2DN\}.
$$
Division in the exponent uses inversion modulo $m$. We claim
$$
                      \sum_{\ell\in\mathcal Q}E_\ell(g)
                                \ll_\lambda sDL .                    \tag{7}
$$
For integral fractions $t/\ell$ use (6) directly, obtaining
$O(sPL)$. For the others form an undirected graph on $B_g$
with one edge per pair and prime denominator, colored by
that prime. Directing an edge records the signed increment
$t/\ell$. The numerator is unique at that prime, since
$4DN<m$. There are no loops. Fixing its residue modulo
$\ell$ leaves possible increments differing by integers
of size $O(N)$. Hence for each vertex and residue only
$O(L)$ neighbors are possible by (6). The degree at any
one color is $O(DL)$.

Take $k=\lceil\log M/\log D\rceil$, a positive bounded
integer in terms of $\lambda$. For a walk of length $k$
using distinct colors the sum of its increments is known
as a rational number from its ordered endpoints, whenever
such a walk exists. Indeed all possible sums agree modulo
$m$ and have absolute value $O_k(N)$ and denominators at
most $D^k$. By (2)
$$
                      ND^{2k}\le NM^2D^2\le M^2N^3=o(p).
$$
Clearing the denominators therefore gives equality over
the integers. Each prime occurs exactly once and its
numerator is nonzero modulo that prime. Thus the reduced
denominator records the unordered colors. For each of their
at most $k!$ orders, clearing denominators and reducing
modulo each prime recovers the residue of the corresponding
numerator. By (6) this gives at most $k!(C L)^k$ walks
per endpoint pair, for a fixed constant $C$.

If the average degree $d_0$ exceeds a sufficiently large
multiple of $kDL$, successively delete vertices of degree
below $d_0/4$. Some nonempty graph remains, since otherwise
the total number of deleted edges would be too small.
From any one surviving vertex there are at least
$(d_0/8)^k$ walks with different colors, by excluding
previous colors one step at a time. The upper bound gives
$d_0\ll_k Ls^{1/k}\le O_k(LD)$. This proves (7), including
the case where the average degree was already small.

## Matching two windows

For $S$ remaining bad generators form all labels
$$
          (g^q,xg^{-h},yg^{-h}),
       \quad q\in\mathcal Q,\quad 0\le h<N,\quad x\ne y\in B_g .
$$
Their total number is $T=SPNs(s-1)$. Write $W$ for the
multiplicity function. Then
$$
                              \sum W^2\ll_\lambda TL .               \tag{8}
$$
For equal strides equality of first coordinates forces
the same generator. For a fixed label the matching start
can then take only $O(L)$ values by (6) applied to the first
row. That start determines both rows.

For different strides $q,q'$ with $g^q=g'^{q'}$, there is
a unique generator $z$ with $g=z^{q'}$, $g'=z^q$ by
coprimality to $m$. A first-row match satisfies
$$
                   x/x'=z^{q'h-qh'},\qquad |q'h-qh'|\le DN.
$$
For each pair of starts let $J$ count the first-row matches.
The number of ordered two-row matches is at most
$J^2\le sJ$. Given $x,x'$, there is at most one admissible
integer exponent, and its equation has at most $O(N/D)$
solutions in the starts since the strides are distinct
primes of size comparable to $D$.

To bound the number of eligible $x,x'$, work separately on
each multiplicative $z$-orbit. Use all cyclic intervals of
length $2DN+1$ in that orbit. Every eligible pair lies in
at least $DN$ common intervals. Sum the product of the
two set occupancies in each interval, using twice the
product at most the sum of their squares. Each ordered
self-pair counted on either side has $z$-distance at most
$2DN$ and appears in at most $2DN+1$ intervals. Since
$z=g^{1/q'}=g'^{1/q}$, the number of eligible pairs is
$O(E_{q'}(g)+E_q(g'))$. This proves that the match count
for fixed $g,g',q,q'$ is
$$
                  \ll s(N/D)(E_{q'}(g)+E_q(g')) .
$$
Given $g,q,q'$ there is at most one possible $g'$. Sum
symmetrically and apply (7). The cost is
$O_\lambda(s(N/D)P S sDL)=O_\lambda(TL)$, proving (8).

## End of the proof

By (4) and the off-diagonal correlation bound after (6),
the labels carry a total of $\gg T\tau^2$ in $|K|$.
Jensen and Cauchy–Schwarz, with (8) and (3), imply
$$
       T\tau^{2r}\ll_r \sum W |K|^r
                       \ll_{\lambda,r}(TL p^{3/2}H)^{1/2}.
$$
All first coordinates have order $m$ and all pairs are
distinct, as required by (3). Since $s\asymp\tau^2 M$ and
$P=N H^{-2}p^{o(1)}$, we obtain
$$
 S\ll_{\lambda,r}\frac{p^{3/2+o(1)}H^5\tau^{-(4r+6)}}{M^2N^2}.
$$
Under (2), this is at most $p^{1-2\lambda+6\eta+o(1)}$.
The local exception count is at most
$p^{1-\lambda+2\eta+o(1)}$. Both save a power over
$\varphi(m)=p^{1-o(1)}$. Taking the union over block sizes
and adjusting the exponent to absorb the norm threshold
$2\tau$ proves (1).

Even if all the parameter labels were distinct, the present
off-diagonal estimate allows mass $p^{3/2+o(1)}$ for small
window exponent. At $MN=p^{1/4}$ the number of labels
available from all generators is at most $p^{3/2}$.
The comparison alone does not settle that endpoint. In
particular (1) leaves exceptional generators and arbitrary
pairs of polynomial-size sets open.

## Projective form and nonsplit tori

The same assertion holds for **either maximal torus** $T$
in $\mathrm{PGL}_2(\mathbb F_p)$, split of order $p-1$
or nonsplit of order $p+1$. Write $\Omega$ for its regular
orbit and replace the entries by
$$
                 \chi(\det(\widetilde x,\widetilde{g^j b})),
                \qquad x\in A\subseteq\mathbb P^1,\quad b\in\Omega .
$$
Use any fixed nonzero lifts. For a good generator the same
estimate is simultaneous in $A,b,M,N$, including images
of either set by arbitrary projectivities. For the column
image apply the inverse projectivity to both sides and
absorb the resulting vertex signs. In the split case the
two fixed points, if present on the row side, cost
$O(M^{-1/2})$. We justify both moment inputs in these
coordinates.

Choose an origin $o\in\Omega$, identifying $\Omega$ with $T$.
Over the algebraic closure diagonalize the multiplication
matrices as in the [two-parameter torus calculation](paley-torus-uniform-arcs.md#the-two-parameter-moment).
In eigenratio coordinates for the parameter and the row,
with origin of ratio one, the branch points $u^j o$ are
exactly the monomials $t^j$. To use the first Gram bound
over the base field, take the double cover of the projective
row line with binary form
$$
                     \prod_{j\in A_0}
                    \det(\widetilde x,U^j\widetilde o),
$$
where $A_0$ is the even-sized odd support of a tuple and
$U$ represents the torus parameter. On an affine chart of
the projective parameter line choose the multiplication
matrix with one coordinate fixed to one. This omits at
most one extra rational parameter. On the open set where
$U$ is invertible and the sections are distinct this is a
smooth proper family, using the line bundle of degree
$|A_0|/2$ on the row line. Over the geometric parameter
field the eigenratio change gives the monomial model up to
a quadratic twist. Such a twist acts by scalars on first
cohomology and leaves the endomorphism representation
unchanged. Thus the irreducibility and trace calculation
of the [Gram proof](paley-geometric-gram.md) apply, with
$O_r(H)$ omitted geometric points and tame ramification.
Indeed the branch sections remain rational over the
geometric function field.

The projective character sum over the whole row line is
the negative trace by counting the points of the cover.
Restricting to $\Omega$ deletes at most two rows. Changing
column lifts can change this sum by a common sign, irrelevant
after squaring. Restoring even factors, deleting small orders
and subtracting the row diagonal now have exactly the same
error estimates as in that proof. This proves the first
bound of (3) on $T$.

For the second bound of (3), the moment of the two rows
$x,ux$ is a sum of closed walks alternating these rows.
Multiplication by $x^{-1}$ puts them at $o,uo$ and gives
columns $x^{-1}u^j o$. Row and column signs cancel around
the walks. They are exactly the walks of the
[torus surface estimate](paley-torus-uniform-arcs.md#a-surface-estimate-for-the-nonpaired-walks)
with row indices zero and one, and odd signed gaps given
up to sign by $A_0\triangle(A_0-1)$. Thus that proof gives
the same second bound.

The remaining argument takes place in a cyclic group.
Translation by $g^{-h}$ can introduce one common sign
per window in (4), since the column sign occurs twice
in every Gram summand. Use the absolute-value inequality
$|C_g(x,y)|\le N^{-1}\sum_h |K_{g^d}(xg^{-h},yg^{-h})|
+2Hd/N$, which is all the proof needs. This completes
the projective extension.
