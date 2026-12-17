# Odd valuations of products on a Paley rectangle

Suppose all the entries in a Paley rectangle are positive. Could one
choose rational representatives that explain many of the squares
by a common number field of bounded degree? Products along an even
rectangle are especially natural for this question. They remove
arbitrary signs attached to vertices and survive every common projective
change of coordinates. Yet even on a restriction preserving the bias,
such an explanation would require a large field.

This is a **conditional written argument**. The only conjectural
input we use is the rational point case of the truncated inequality
in [Theorem A of the Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex).
We have not verified the external proof. This result concerns rational
square classes. It leaves the Paley discrepancy conjecture open.

## A restriction with a uniform estimate for all lifts

Fix an integer $t\ge2$ and real numbers $\epsilon,C>0$. From any
two sets $A,B\subseteq\mathbb F_p$ of sizes at least $p^\epsilon$
we can select disjoint $U\subseteq A,V\subseteq B$ of equal size
$m=\lceil p^\beta\rceil$ for a sufficiently small fixed $\beta>0$.
We can preserve the absolute relative bias up to a loss
$O_{t,C,\epsilon}(p^{-\epsilon/2})$, also for a prescribed signed
kernel of magnitude at most one.

Lift each of these $2m$ sites to **any** point of
$\mathbb P^1(\mathbb Q)$ with the required reduction, using primitive
integer coordinates. Write $[x,y]$ for the determinant of two lifts.
Take $2t$ independent uniform samples on each side, with replacement.
Define
$$
 F=\prod_{i,j=1}^{2t}[x_i,y_j],\qquad
 \operatorname{sf}(a)=\prod_{\ell:\ v_\ell(a)\ {\rm odd}}\ell
                   \quad (a\in\mathbb Q^\times).
$$
Then
$$
 \sup_{c\in\mathbb Q^\times}
 \Pr\{\operatorname{sf}(cF)\le m^C\}\ll_{t,C,\epsilon} m^{-t}.         \tag{1}
$$
The restriction works simultaneously for every choice of lifts,
including those chosen after seeing the matrix. The lifts and twist
are fixed before sampling. With $c=1$ the probability is at least
$m^{-t}$, by requiring each consecutive pair of sampled rows to agree.
The sample exponent $\beta$ can decrease as $C$ or $t$ grows.

### What the abc input would have to detect

The exceptional intervals in
[Theorem D of the abc paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
concern proportional radical deficits. Even having both $z$ and
$1-z$ rational squares need not give a deficit. The primitive triple
$9+16=25$ has radical $30$. Moreover, with the usual representatives
between zero and $p-1$, a cross-ratio on the restrictions below has
logarithmic height between $\log m-O(1)$ and $2\log p+O(1)$. These
occupy only boundedly many dyadic intervals for fixed $\beta$.
Instead we count odd valuations of the entire product at once.

## A divisor calculation on configurations

Let $6\le r\le s$ be even, $N=r+s$. Take $r$ distinct red labels and
$s$ distinct blue labels, with no overlap. Write $F_{r,s}$ for the
product of all mixed determinants. Its square class is unchanged by
scaling the lifts and by a common projectivity, because the vertex
degrees and the total degree in the matrix determinant are even.

Normalize three labels to $0,1,\infty$. Let $Y=(\mathbb P^1)^{N-3}$
and blow up the diagonals of clusters of three or more labels in
decreasing order of cluster size, using proper transforms. A cluster
can contain at most one fixed label. By
[Li, Theorems 1.2 and 1.3 and the example following 1.3](https://arxiv.org/pdf/math/0611412#page=2),
this yields a smooth projective compactification $X$ with simple
normal crossings boundary. The components $E_I$ correspond to
clusters $I$ of size $2\le k\le N-2$ with at most one fixed label.
Pairs give the ordinary diagonals. Write $i,j$ for the numbers of
red and blue labels in $I$.

The pullback of a pair diagonal has multiplicity one at $E_I$ if
both labels belong to $I$, and zero otherwise. This follows at the
generic point of the cluster, away from deeper collisions, where
each internal difference vanishes to first order. The canonical
discrepancy is $k-2$ since the center has codimension $k-1$. Thus
the odd part of the divisor of a rational representative of $F_{r,s}$
is supported exactly on
$$
                D=\sum_{i,j\ {\rm odd}} E_I .
$$
Indeed a local change of trivialization changes the product by a
square, and the order modulo two is $ij\bmod2$.

Let $A_0$ be the pullback of $\mathcal O(1,\ldots,1)$ on $Y$.
We claim that $K_X+D/2-A_0/(3N^3)$ is rationally equivalent over
$\mathbb Q$ to an effective rational boundary divisor. Assign the
weights $-u,v,-w$ to red pairs, mixed pairs and blue pairs, where
$$
 v=2/r+1/(6rs),\qquad u=(sv-2)/(r-1),\qquad w=(rv-2)/(s-1).
$$
Every vertex has weighted degree two. On $Y$ a diagonal contributes
one hyperplane at each moving endpoint, so the weighted sum represents
$-K_Y$. A pair of fixed labels contributes zero. Pulling back gives
the following coefficient of $E_I$ in $K_X+D/2$,
$$
 c_I=i+j-2+\binom i2 u+\binom j2 w-ijv+
                   \tfrac12\mathbf1_{i,j\ {\rm odd}} .              \tag{2}
$$
The degree equations and evenness of $r,s$ make (2) invariant under
$(i,j)\mapsto(r-i,s-j)$. For a pair on either side of the partition,
the coefficient is $u,w$ or $1/2-v$, each at least $1/(6N^2)$.
Otherwise orient the partition so $2i\le r$. As $i+j\ge3$,
$$
 r(i+j-2)-2ij=(r-2i)(i+j-3)+r-9/2+(2i-3)^2/2\ge r/4 .
$$
The excess mixed weight costs at most $ij/(6rs)\le1/6$, giving
$c_I\ge1/12$. Finally weight **every** pair by $1/(N-1)$ to
represent $A_0$. Its boundary coefficients are $\binom{k}2/(N-1)$,
at most $N/2$. This proves the claim.

For a rational configuration $P$ in the open and a prime $\ell$
outside a fixed finite set, let $n_\ell$ be the intersection
multiplicity with $D$. The parity is $v_\ell(F_{r,s}(P))\bmod2$.
One can spread the local trivializations, divisors and the equality
modulo twice a divisor over the integers away from finitely many
primes. Even at a meeting of several components we have
$$
 2\mathbf1_{n_\ell>0}\le n_\ell+(n_\ell\bmod2).
$$
Using the count truncated **once for the union**, and the lower
bounds at omitted places for the local heights of an effective
divisor, gives
$$
 2N^{(1)}(D,P)\le h_D(P)+\log\operatorname{sf}(F_{r,s}(P))+O(1).
$$
Apply Theorem A to $(X,D,A_0)$ with degree bound one and tolerance
$1/(6N^3)$. The line bundle is big and the rational discriminant
term vanishes. Outside a fixed proper closed subset, the inequality
for $h_{K_X+D}$ and the effective divisor above imply
$$
 \log\operatorname{sf}(F_{r,s}(P))
       \ge h_{A_0}(P)/(3N^3)-O_{r,s}(1).                            \tag{3}
$$

## Excluding all exceptional configurations at once

Take every even $6\le r,s\le4t$, exchanging colors as needed.
Pull each exceptional locus back by normalization to distinct affine
labels. The map is dominant, so clearing denominators gives a fixed
nonzero integer polynomial vanishing on each exceptional locus.
Choose $h$ to dominate all degrees and arities and at least four.

Here we strengthen the [generic restriction](paley-generic-restriction.md)
by requiring goodness at coefficient height $M=\lceil m^a\rceil$,
where $a>1$ is fixed so large that
$$
           a(N-3)/(3N^3)>18C\quad(12\le N\le8t).
$$
The forbidden count there at $2m$ is $O_h(m^h M^{\binom{2h}h})$.
Choose $\beta$ with $\beta(h+a\binom{2h}h)<\epsilon/2$ and
$\beta a<1$. The same greedy selection gives the stated loss.
All the fixed exceptional polynomials now have coefficients bounded
by $M$ for large $p$. Rational vanishing would imply vanishing
modulo $p$ because the original affine labels are finite and distinct
modulo $p$. Thus all lifts avoid the exceptional loci.

Each normalized moving coordinate has logarithmic height at least
$\log(M/4)$. Otherwise equating a cross-ratio on four distinct sites
to the resulting reduced fraction and clearing denominators produces
a forbidden nonzero quadratic polynomial. The height $h_{A_0}$ is
the sum of these heights up to $O(1)$. By (3) this proves
$$
 \operatorname{sf}(F(I,J))>m^{18C}
 \quad\text{for all even supports with }6\le |I|,|J|\le4t,            \tag{4}
$$
where $F(I,J)$ denotes the product on two subsets without repetitions.

## Repetitions and an arbitrary twist

The square class of the sampled product only depends on the two
supports of odd multiplicity. Order their even sizes as $k\le d$
by exchanging sides if necessary. Empty supports cost $O_t(m^{-t})$
by pairing. For the other sizes make a graph from $k$-subsets to
$d$-subsets, with an edge for $\operatorname{sf}(cF(I,J))\le m^C$.
Write $E$ for the number of edges.

If $T=J\triangle J'$ has size at least six, each common neighbor
$I$ satisfies $\operatorname{sf}(F(I,T))\le m^{2C}$. Indeed $c^2$
drops out and $\operatorname{sf}$ is submultiplicative. Thus $k\le4$
by (4) whenever there is such a neighbor. If their union contains
at least nine labels, choose at most nine neighbors covering at
least nine labels. In the binary span of these neighbors each
support $I'$ satisfies $\operatorname{sf}(F(I',T))\le m^{18C}$.
If a support has size at least six, form it by adding generators
one at a time. At the first crossing the size is six or eight,
contradicting (4) since $4t\ge8$. But if every word has weight
at most four, at most eight coordinates are active. Each active
coordinate is present in half the words by translation. This proves
that there are at most $2^8$ common neighbors.

For each $J$ there are $O_t(m^2)$ possible $J'$ at distance less
than six, since at most two elements are changed. Summing squared
degrees on the $k$-side gives
$$
 E^2/m^k\ll_t Em^2+m^{2d},
 \qquad E\ll_t m^{k+2}+m^{d+k/2}.
$$
A particular $k$-support is realized by $O_t(m^{t-k/2})$ ordered
tuples. Reserve one slot for each odd label and pair the remaining
slots. Thus the probability for these two sizes is
$$
 \ll_t E m^{-2t-(k+d)/2}
 \ll_t m^{-2t+2+(k-d)/2}+m^{-2t+d/2}\ll_t m^{-t},
$$
using $k\le d\le2t$ and $t\ge2$. Summing proves (1).

## The obstruction at the original prime

For a stronger restriction see [packing across disjoint grids](paley-packed-fields.md).
It removes the factor $D$ in (5) for arbitrary fixed polynomial
degree bounds and allows unequal even sample sizes.

For every number field $K$ of degree $D$ the kernel on rational
square classes has size at most $D$. Indeed $j$ independent classes
in the kernel generate, by adjoining their square roots, a subfield
of degree $2^j$. Applying (1) to their classes shows that even
allowing small rational factors,
$$
 \Pr\{\exists\,1\le q\le m^C,\ q\in\mathbb Z,\ qF\in K^{\times2}\}
                       \ll_{t,C,\epsilon} D m^{-t}.                  \tag{5}
$$
For if $qF$ has rational class $c$ in the kernel, then
$\operatorname{sf}(cF)=\operatorname{sf}(q)\le m^C$. No union
bound over the possible $q$ is needed.

All determinants are units at $p$. Put $M(x,y)=\chi_p(x-y)$ on the
restricted rectangle. Multiplying even numbers of determinants
removes the projective scalings modulo $p$. For any row and column
signs multiply $M$ by them to form $M'$. Jensen twice gives
$$
 \mathbb E\chi_p(F)=
 \mathbb E_{y_1,\dots,y_{2t}}
  \left(\mathbb E_x\prod_j M'(x,y_j)\right)^{2t}
 \ge |\mathbb E_{x,y} M'(x,y)|^{4t^2}.
$$
At least half the products are squares modulo $p$, regardless of
bias. By (5), accounting for a fixed positive fraction in a common
field requires degree $\gg_{t,C,\epsilon} m^t$. This rules out one
way of lifting modular squares. At $p$ the boundary count in (3)
is zero whatever the signs, so the argument cannot estimate the
displayed expectation from above. See also the
[construction of independent rational classes](paley-square-fibers.md#independent-square-classes-can-carry-every-prescribed-sign-table-from-the-field).

## Verification

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOddBoundary.lean)
checks complement symmetry, the large-cluster inequality, truncation
and the combination of height inequalities, the binary support bound,
and the two finite estimates for the graph. The
[probe](../../../scripts/probes/probe_paley_odd_boundary.py)
checks 321,999 cluster calculations, 514,835 ordered tuples, 162,648
ordered pairs of graph vertices in a binary model and 1,024 crossing
tests. The geometric proof, restriction with the enlarged coefficient
height and sampling argument remain written.
