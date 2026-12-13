# Adding the same geometric progression to two sets

Let $A,B$ be **any two nonempty subsets** of the prime field
$\mathbb F_p$, fixed before the generator is chosen. For $g$
a generator of the nonzero squares put
$$
       S_g(H)=\{g,g^2,\ldots,g^H\},\qquad
       U_H=A+S_g(H),\quad V_H=B+S_g(H).
$$
Use ordinary sets, with one copy of each element regardless of
the number of representations. Write $\chi$ for the quadratic
character, extended by zero.

**Written theorem.** Fix $0<\epsilon<1/4$. There is a
$\delta>0$ depending only on $\epsilon$ such that outside an
$O_\epsilon(p^{-\delta})$ fraction of the generators, we have
$$
  \sup_{|f|,|h|\le1}
  \left|\mathbb E_{x\in U_H,y\in V_H}
                      f(x)h(y)\chi(x-y)\right|
          \ll_\epsilon p^{-\delta}                                  \tag{1}
$$
simultaneously for **every integer $H\ge p^\epsilon$**.

The weights may be complex and chosen after the generator
and length. Thus (1) also controls all pairs of constant-density
subsets. Singleton parents give two
possibly identical translates of the same short progression.
The theorem requires no additive structure of the parents.
They must be fixed independently of the generator. The argument
uses averaging over generators and does not prove the estimate
for a prescribed generator. For longer lengths the
[matching-center formula](paley-translated-unions.md)
works with adaptive parents and isolates the exact term
that could prevent cancellation at a prescribed generator.

There are two difficulties. A typical generator must work
for weights chosen after it, so an average of the signed sum
itself has the wrong quantifiers. Also uniform sampling of
a label and an exponent gives a nonuniform law on the sumset.
We handle these issues separately.

## A fixed difference and four polynomial factors

Fix $d\in\mathbb F_p$ and $2\le K\le p^{1/2-\epsilon/10}$.
For $1\le i,j\le K$ put
$$
          C_{g,d}(i,j)=\chi(d+g^i-g^j).
$$
Let $J_{g,d}$ be the largest absolute average of this matrix
against two bounded weights, one on each index. Two applications
of Cauchy–Schwarz give
$$
 J_{g,d}^4\le
 \mathbb E_{i_0,i_1,j_0,j_1}
          \prod_{a,b=0}^1 C_{g,d}(i_a,j_b).                          \tag{2}
$$
The right side is nonnegative at every field parameter $g$,
since it averages squares of inner products. This allows us
to average it over the entire field, at cost
$p/\varphi((p-1)/2)=p^{o(1)}$ when restricting back to
generators. See the [elementary totient estimate](paley-progression-shifts.md#excluding-a-short-interval-of-ratios).

For uniform independent indices consider
$$
           P(X)=\prod_{a,b=0}^1(d+X^{i_a}-X^{j_b}).
$$
Except for probability $O(1/K)$, this polynomial has
a simple root belonging to just one factor. Roots may be
taken in the algebraic closure. This estimate separates the
loss from repeated indices from the square-root error in the
character sum.

**When $d=0$.** Outside probability $O(1/K)$ the four
absolute gaps $|i_a-j_b|$ are nonzero and distinct. Indeed
each equality imposes one of two nontrivial linear equations
on the four indices. A primitive root of unity of order the
largest gap is then a private simple root, since $K<p$.

**When $d\ne0$.** Write $i=i_0,j=j_0$, $r=\max(i,j)$.
Exclude $i=j$, $i=2j$ and $j=2i$, at cost $O(1/K)$.
At a multiple root $x$ of $F=d+X^i-X^j$ we have
$$
                 x^i-x^j=-d,\qquad i x^i-j x^j=0 .
$$
The two powers are uniquely determined as $0<|i-j|<p$.
Since $x\ne0$, there are at most $\gcd(i,j)\le r/3$ such
roots. All are double, since the nonzero roots of $F'$ are
simple and $p$ is odd. Thus at least $r/3$ roots are simple.

Write $W$ for the $s\ge r/3$ simple roots. For each other
factor fix one endpoint exponent and vary a fresh exponent $k$.
Let $W_k$ be the subset of $W$ shared by this factor. For
$k\ne l$ we have $|W_k\cap W_l|\le|k-l|$ since the common
nonzero roots satisfy $x^{k-l}=1$. In any exponent interval
of diameter at most $s/20$ there can be at most three choices
with $|W_k|\ge s/3$. Otherwise the union of four of these
subsets has size at least $4s/3-6s/20>s$ by inclusion-exclusion.
Partitioning $[1,K]$ into $O(K/s)$ such intervals gives
probability $O(1/s)$ of sharing a third of the roots.

If none is private, one of the three other factors must share
at least a third. For the opposite corner condition on one
of its fresh indices before varying the other one. A union
bound and $\mathbb E(1/r)\le2/K$ give failure probability
$O(1/K)$. This order cannot improve since $i_0=i_1$ alone
makes every factor occur twice.

For a successful tuple $P$ has degree at most $4K$ and is
not a constant times a square. The
[multiplicative Weil bound, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35)
bounds its normalized complete character sum by $4K/\sqrt p$.
One can divide by the leading coefficient before applying
the monic statement. The failed tuples cost at most one each.
Consequently, uniformly for every prescribed $d$,
$$
        \mathbb E_g J_{g,d}^4
        \ll p^{o(1)}(K^{-1}+K/\sqrt p).                            \tag{3}
$$
This estimate has no union bound over $p$ different shifts.

## Working with the actual sumsets

Let $K_0=\lfloor p^{1/2-\epsilon/10}\rfloor$. Take lengths
$K$ obtained by successive integer halvings from $K_0$, stopping
at the last one at least $p^\epsilon$. Each integer $H$ between
$p^\epsilon$ and $K_0$ lies in some $[K/2,K]$.

By Jensen and (3),
$$
 \mathbb E_g\left(\mathbb E_{u\in A,v\in B} J_{g,u-v}\right)^4
             \le p^{-\epsilon/10+o(1)} .
$$
Markov and the union bound over $O(\log p)$ lengths give, for
example, $\mathbb E_{u,v} J_{g,u-v}\le p^{-\epsilon/100}$ at
all these lengths outside a power-small fraction of generators.
The matrix at any shorter length $K/2\le H\le K$ is controlled
by the same estimate with a factor four by extending the
weights by zero.

For such a length $K$, take a prescribed subset of $A$ of size
$$
          n_A=\min\left(|A|,\left\lfloor
                          p^{1-\epsilon/20}/K^2\right\rfloor\right).
$$
Two distinct pairs $(u,i),(u',i')$ give the same sum only when
$u+g^i=u'+g^{i'}$. For $i=i'$ this is impossible. Otherwise
at most $K$ field parameters solve the nonzero polynomial equation.
Thus the expected number of distinct ordered colliding pairs
among these $n_A K$ inputs is at most
$$
             (n_AK)^2 K p^{-1+o(1)}
                 \le n_AK\,p^{-\epsilon/20+o(1)} .
$$
For all lengths in the list and both parents, except for a
power-small fraction of generators, there are fewer than
$n_AK/4$ such collisions on the first side and correspondingly
on the second. Decreasing the length to $H\ge K/2$ can only
remove collisions. We have
$$
        |U_H|\ge n_A H/2,\qquad |V_H|\ge n_B H/2.                     \tag{4}
$$

If neither size was truncated, the product of the cardinalities
is at least $|A||B|H^2/4$. Write $r_U(x)$ for the number of
representations $x=u+g^i$ at length $H$, and likewise for $V$.
In the double sum over original inputs use weights
$f(u+g^i)/r_U(u+g^i)$ and $h(v+g^j)/r_V(v+g^j)$. This counts
each actual sumset pair with its desired weight exactly once.
For fixed $u,v$ these are bounded weights on the two exponent
indices, so the estimate from (3) applies. The change of
normalization by (4) loses at most a factor four, proving (1)
in this case.

## Large sides and longer lengths

If either size was truncated then its sumset has size
$\gg p^{1-\epsilon/20}/K\gg p^{1/2+\epsilon/20}$ by (4).
The other side has size at least $H$ because the powers are
distinct and the parent is nonempty. These sizes give a
power saving directly.

Indeed suppose $|U|\ge p^{1/2+\lambda}$ and $|V|\ge p^\epsilon$
with fixed $\lambda>0$. Raise the absolute bounded-weight
mean to an even power $2j$, apply Hölder in $U$ and extend
the resulting nonnegative sum to the whole field. In the
expansion over $2j$ column labels, the tuples with all
multiplicities even have probability $O_j(|V|^{-j})$ by pairing.
Every other complete sum is $O_j(\sqrt p)$ by
[the tuple character bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean).
Thus the $2j$-th power is
$$
                  \ll_j\frac{p|V|^{-j}+\sqrt p}{|U|}.
$$
Take $j>1/\epsilon$ and interchange sides when needed.

This proves (1) through $K_0$. For longer lengths we first record what is already
known for the two separate displacement cases. Set
$N=\min(H,(p-1)/2)$. For $N\ge p^{9/20}$, outside a
power-small fraction of generators we have
$$
                   J_{g,d}(N)\ll p^{-c}                              \tag{5}
$$
for some absolute $c>0$, simultaneously for **all** $d$
and $N$. Here the argument $N$ denotes the matrix length.

* When $d\ne0$ apply
  [the two-center estimate](paley-shifted-energy.md)
  with both sets equal to $S_g(N)$ and shift $-d$. Its
  hypotheses hold since the product set has size at most
  $2N$ and $N^3\ge p^{27/20}$. This works for every generator.
  Its normalized operator norm dominates $J$ by Cauchy–Schwarz.
* When $d=0$, take a uniform primitive root $h$ and set
  $g=h^2$. This induces the uniform measure on generators
  of the squares by surjectivity of reduction of units.
  Use [uniform torus arcs](paley-torus-uniform-arcs.md)
  in the split torus, length $2N\le p-1$, both starts $h$.
  Taking the even powers of $h$ gives our matrix. Compression
  does not increase the operator norm, so the ratio to the
  side length loses at most a factor two.

These two written results use additional arithmetic inputs,
including [Lewko's incidence estimate](https://arxiv.org/pdf/2609.27023#page=2)
for the nonzero shift. They are unnecessary for the result
up to $K_0$.

To finish choose $0<\eta<\min(\epsilon,c/4)$ and run the
short-length argument with $\eta$ in place of $\epsilon$.
If either parent has size at least $p^\eta$, at
$K=H=\lfloor p^{1/2-\eta/10}\rfloor$ its sumset has size
at least a constant times
$$
       \min\{p^\eta K,\ p^{1-\eta/20}/K\}
                 \gg p^{1/2+\eta/20}.
$$
The other sumset has at least $K$ elements. Both sizes can
only increase for longer lengths, so the large-side estimate
continues to hold with, for example, $\lambda=\eta/30$.
If instead both parents have size below $p^\eta$, for every
longer length apply (5) with inverse representation weights
at length $N$. The sumsets are unchanged by capping at the
order. Since their sizes are at least $N$, the normalization
cost is at most $|A||B|<p^{2\eta}$. This leaves a power saving
and completes the proof.

## Why adding the progression matters

For a fixed exponent $i$ the common translate gives back the
original kernel exactly,
$$
        \chi\big((u+g^i)-(v+g^i)\big)=\chi(u-v).
$$
The event $i=j$ has probability $1/H$ in the two-index
average. The four-factor bound allows its full contribution.
For a singleton parent on each side, even the optimum weighted
average on a progression of length $H$ can detect an individual
row at scale $1/H$ by selecting its signs on the columns.
Consequently one cannot recover an estimate on the original
sets by dividing the present upper bound by the density of a
single translate pair.

This is a written result for the enlarged sets. It uses the
external multiplicative Weil bound in (3). Neither the reduction
to private roots nor the uniform sumset conclusion has been
formalized in Lean. The unrestricted Paley problem is open.
