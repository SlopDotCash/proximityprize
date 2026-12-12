# The sharp extra-agreement estimate also holds when the field and length are comparable

Use the notation of [the pencil and Hayes-character argument](general-extra-agreements.md).
The conclusion
\[
             L(k+d)=(1+o(1)) Z_d,\qquad
             Z_d=\binom n{k+d}/(n p^{d-1})
\]
holds for fixed \(d\ge2\) under the single asymptotic condition
\(p^{d-1/2}=o(n^d)\). In particular this includes **every bounded
index** \((p-1)/n\). For growing \(d\) it suffices that
\[
       d\log(2d)=o\!\left(\log\frac{n^d}{p^{d-1/2}}\right)
\]
with the logarithm positive. We retain \(n\mid p-1\), the same
four rates, and arbitrary positive widths. The conclusion concerns
a different asymptotic range from the sponsor lengths at their
designated primes.

We sharpen the leading constant by proving that almost every error
tuple gives a pencil with geometric symmetric monodromy. A random
column then contains the expected proportion of its split fibers,
uniformly over all prime-field pencils. We also separate the columns
used by near-rational received words. All arguments below are written
mathematics.

Put \(m=d+1\), \(h=k+d\), \(N=n-h\), \(r=(p-1)/n\),
and \(M=n^d/p^{d-1}\). The hypotheses imply
\[
 d\log(2d)=o(\log n),\qquad p\le n^{4/3},\qquad
 e^{O(d\log(2d))}\sqrt p=o(M)
\]
for every absolute constant in the last exponent. Work throughout
for sufficiently large \(n\). The lower bound and the negligible
cost (3) of messages with more than \(h\) hits follow from the
linked argument. Pack the rows over the algebraic closure as there.

## Generic symmetric monodromy on arbitrary graphs

For a graph of \(N\gg n\) points \((x,y)\) having pairwise
distinct first coordinates and nonzero second coordinates in the
algebraic closure, take an ordered tuple \((x_i,y_i)_{i=1}^m\)
of distinct points. Let
\[
       L=\prod_i(X-x_i),\qquad Q(x_i)=y_i,\qquad\deg Q<m.
\]
Then all but an \(o(1)\) fraction of the tuples give geometric
monodromy \(S_m\) for \(L/Q\). The error is uniform in the graph.

First, consider a product of \(m\) irreducible plane curves,
each of degree less than \(p\), on each of which \(x\) is
nonconstant and \(y\) is not identically zero. We show that
the generic tuple gives an indecomposable map with a simple branch
value. Here and below a simple branch value has just one point
of index two and all other preimages unramified.

A decomposition with inner degree \(a\ge2\) and outer degree
\(b\ge2\) would partition the \(m\) roots into \(b\) blocks
of size \(a\). Write \(L_B\) for the monic locator of a block.
For two distinct blocks \(B,C\), the ratio \(L_B/L_C\)
is a normalization of the inner map. Consequently on \(B\)
the denominator \(Q\) must be proportional to \(L_C^b\).
Indeed evaluating the degree-\(b\) homogeneous denominator of
the outer map on \((L_B,L_C)\) gives the original denominator
up to scale, since this presentation has no base point. For
\(i\ne j\) in \(B\) we would therefore have
\[
        y_i L_C(x_j)^b-y_j L_C(x_i)^b=0.
\]
This polynomial of degree at most \(m+1\) does not vanish
identically on the product. Set one root of \(C\) equal to
\(x_i\) at a generic finite value with \(y_i\ne0\), keeping
the others away from \(x_j\). There are at most \(m^m\)
partitions to test.

For simplicity of a branch value, use
\(\Delta(t)=\operatorname{disc}_X(L+tQ)\) of degree at most
\(D=2m-2\) in \(t\). It has nonzero constant term. The
absence of a simple finite root means the degree-\(D\) polynomial
\(P(T)=T^D\Delta(1/T)\) has no simple **nonzero** root.
This holds precisely when
\[
                  P\mid (T P')^D.
\]
The closed condition is given by polynomially many coefficients
of degree polynomial in \(m\) in the tuple variables, after
clearing powers of the Vandermonde determinant. Indeed the
coefficients of \(L,Q\) have polynomial degree after a common
denominator, the discriminant is a determinant of size \(O(m)\),
and the division of degree \(O(m^2)\) uses at most \(O(m^2)\)
steps of pseudo-division. A simple finite root gives a simple
branch value by the tame discriminant formula, since the fibers
are monic, \(Q\) is coprime to \(L\), and \(m<p\).

To see that the closed condition is proper on every product,
it suffices to consider curves of degree less than \(p\), which
is all that will be needed. Choose a generic value \(c\) for
the first two abscissas, with finite nonzero ordinates \(A,B\),
allowing \(A=B\). Use formal series \(x_1=c, x_2=c+\epsilon\)
on the corresponding curves, keeping the other abscissas
distinct and away from \(c\). The two projections are generically
étale by the degree bound. Set
\(C=\prod_{i>2}(c-x_i)\ne0\).
Lagrange interpolation gives \(Q\) coefficient poles of order at
most one in \(\epsilon\) and
\[
       Q(c+\epsilon u)=(1-u)A+uB+O(\epsilon).
\]
For \(t=\epsilon^2 v\), the polynomial
\((L+tQ)(c+\epsilon u)/\epsilon^2\) reduces to
\[
                 C u(u-1)+v((1-u)A+uB).
\]
Its quadratic discriminant is
\(C^2-2C(A+B)v+(A-B)^2v^2\).
There is a simple finite nonzero root: for \(A=B\) it is linear,
and otherwise its discriminant is \(16C^2AB\ne0\).
At the double root in \(u\) the second derivative is \(2C\),
and the derivative with respect to \(v\) is nonzero (otherwise
\(u=0,1\) would give \(A=0\) or \(B=0\)).
The two equations of vanishing and vanishing first derivative
therefore lift by the formal implicit function theorem. The remaining
\(m-2\) roots stay simple by reduction at the distinct other
abscissas. This gives a simple finite branch value over the Laurent
series field and proves properness on the product.

Finally, avoiding each of these conditions costs \(o(1)\) in
total on the original graph. Here are details to handle arbitrary
ordinates. Fix a polynomial degree bound \(D_0=m^{O(1)}\) on the
tests. Partition the graph greedily into pieces of size at least
\(\sqrt n\) on irreducible curves of degree at most \(D_0\), until
there is no such piece. Discard the remaining pool only if its size
is less than \(n^{3/4}\), at cost \(O(m n^{-1/4})\) in sampling.
For a large remaining pool use the entire affine plane as its
ambient variety. The nonidentity arguments above also work with
a plane factor by restricting to a horizontal line at a nonzero
ordinate. No curve used can have constant abscissa or zero ordinate.

Condition independently on the pieces of the sampled points.
For a polynomial nonzero on the ambient product, its vanishing
probability is at most
\[
               m\max(D_0^2/\sqrt n,D_0 n^{-1/4}).
\]
Indeed in one variable use Bézout on the curve piece, or factor
the polynomial into at most \(D_0\) irreducibles in the residual
pool. Induct by fixing a point of the last ambient factor such
that the specialized polynomial is nonzero on the other factors.
For a simultaneous vanishing test use one polynomial nonzero
on that particular product. The union bound over partitions still
tends to zero. Sampling without replacement has the same conclusion
since \(m^2/N=o(1)\).

Indecomposability implies primitivity by intermediate fields and
Lüroth's theorem. A simple branch contributes a transposition.
A primitive permutation group with a transposition is symmetric:
the edges of its conjugates have a component partition preserved
by the group, so their graph is connected and the edge
transpositions generate the symmetric group.

## Heavy interpolants and middle-size rational agreements

For an exact-hit message use the graph \((u,g(u))\) on its
errors from Section 1 of the linked argument. Set
\(\alpha=n^{-1/10}\). If no bad interpolant \(B\) agrees with
this graph on at least \(\alpha N\) sites, all but \(o(1)\) of
its ordered tuples are good. Indeed after fixing the first \(m-1\)
sites, interpolants with zero constant coefficient form an affine
line of direction \(X\prod_{i<m}(X-x_i)\). This direction has
degree \(m\) and simple roots, so at most \(2m\) parameters give
a degree drop or a repeated root. The last site therefore fails
with probability \(O(m\alpha)\).

A heavy bad interpolant gives \(R=f+L_A/B\) of numerator and
denominator degrees at most \(h,m\) agreeing with the centre
at \(s\ge h+\alpha N-m\) sites. Call this case middle if
\(s\le n-N/1000\); otherwise call it near. All middle cases
combined cost \(o(Z_d)\). To verify this, fix \(s\), put
\(k'=h+m+1\), \(c=6m\), and count columns of size \(k'+2c\).
Each column has at most one rational function of these degree
bounds with at least \(k'+c\) agreements there: two such would
agree at \(k'\) sites, more than the cross-product degree.
Thus the number of middle functions with \(s\) hits is at most
\[
 \frac{\binom n{k'+2c}}{\binom s{k'+c}\binom{n-s}c}.
\]
Each accounts for at most
\(\sum_{j=0}^m \binom{n-s}j\binom s{h-j}\)
messages, since at most \(m\) sites of \(A\) can fail to agree
with \(R\) and a hit set determines a message. The ratio
\(\binom s{h-j}/\binom s{k'+c}\) is at most
\((O(1)/\alpha)^{2m+1+c}\), by consecutive ratios.
Using \(n-s\gg n\) and summing over \(s\) gives at most
\[
      \binom nh e^{O(m\log m)}
          n^{1+m-c+(2m+1+c)/10}=o(Z_d),
\]
since \(np^{d-1}\le n^{1+4(d-1)/3}\).

## A sharp column estimate

For any prime-field pencil with simple fiber at the value of zero
as in the linked good-column argument, and with symmetric geometric
monodromy, the ordered-root cover has exactly **one** geometric
component. Indeed the symmetric group acts transitively on all
orderings. The Kummer extension in that argument is still a field.
The count there is therefore bounded by
\[
 \frac{p+1}{r^m}+e^{O(m\log m)}\sqrt p
       \le (1+o(1))M,
\]
where \(p/r^m=M(n/p)(p/(p-1))^m\). This counts all ordered
split fibers in the whole group. Distinct unordered fibers are
disjoint since a rational function has just one value at each point.

Let \(U\) be a uniform column of size \(h+m\) in the whole grid,
and put \(\rho=(h+m)/n\). Except for a fraction at most
\(\exp(-n^{1/3})\) of columns, **simultaneously for all these
pencils**, the number of ordered split tuples contained in \(U\)
is at most
\[
                         (1+o(1))\rho^m M .                    \tag{A}
\]
To see this take independent site bits of probability \(\rho\).
The unordered fiber inclusion indicators for a fixed pencil are
independent of mean \(\rho^m\). Their sum has mean at most
\((1+o(1))\rho^m M/m!\), and
\(\rho^m M/m!\ge n^{1/2-o(1)}\). The Chernoff upper tail at
an additional \(n^{-1/30}\rho^m M/m!\) above this upper bound
is at most \(\exp(-n^{2/5})\) for large \(n\), by the standard
exponential moment estimate. Conditioning on the column size
costs at most \(n+1\), and there are at most \(p^{2m+2}\)
pencils. This proves (A).

Count only incidences with good tuples and symmetric monodromy.
An actual column with two distinct unordered tuples determines
one prime-field pencil by Section 2 of the linked argument.
Changing the reference locator translates the pencil parameter and
rescales its direction. Indeed any two different monic locators
determine their affine line, and every choice of reference gives
the same line. Thus a single symmetric good tuple suffices.
A single unordered tuple costs only \(m!=o(\rho^m M)\), and
the exceptional columns in (A) are negligible even at the trivial
bound \(n^m\). For every message with no heavy bad interpolant,
the preceding results give at least \((1-o(1))(N)_m\) incidences.
Counting all columns would therefore give
\[
   (1+o(1))\binom n{h+m}\frac{\rho^m M}{(N)_m}
    =(1+o(1))\binom nh\frac{M}{n^m}
    =(1+o(1))Z_d .                                             \tag{B}
\]
Here \((N)_m\) denotes the falling factorial. To combine this
estimate with the near case we must also account for which
columns are still available.

## Keeping one leading constant

There is at most one near function \(R\) by cross multiplication.
Write \(S_0\) for its hit set and \(E\) for the complement, of
size \(b_0\). If there is no near function, (B) finishes the proof.
For a given \(J\subseteq E\) call it reserved if some exact-hit
message with \(A\cap E=J\) has a near representation
\(R=f+L_A/B\) from a heavy bad interpolant.

For every reserved \(J\), **all** messages with that intersection
satisfy (7) of the linked argument for the same denominator \(D_0\)
and some nonzero scalar \(c\). Indeed the reference representation
gives \(X\mid D_0\), \(\deg D_0\le m-|J|\) and
\(\deg(D_0R)\le h-|J|\). For every other such message
\(D_0(R-f)\) vanishes on \(A'=A\setminus J\), has degree at most
\(h-|J|\), and is nonzero at zero. It is thus a scalar times
\(L_{A'}\). Therefore the residue and Hayes-character estimate
of Sections 4–5 applies to all messages in that class. Its bound
is uniform and gives at most
\[
              (1+o(1))\frac{\binom{n-b_0}{h-|J|}}{n p^{d-1}}
\]
per reserved intersection, including the high-degree modulus case.

If \(b_0>\sqrt n\), the reserved classes have negligible total
weight among all \(h\)-sets, since each has \(|J|\le m\).
For instance independent bits of probability \(h/n\) give a
binomial lower tail exponentially small in \(b_0\), and conditioning
on the subset size costs at most \(n+1\). Use (B) for the others.

If \(b_0\le\sqrt n\), count only tuples avoiding \(E\)
for the remaining messages. This removes at most
\(O(m b_0/N)=o(1)\) of the ordered tuples per row, and the
resulting column has the same intersection with \(E\) as the
message's hit set. Thus (B) is multiplied by the probability
of an unreserved column, up to a negligible additive error
from the exceptional columns. Under uniform subset sampling at
sizes \(h\) and \(h+m\) the probabilities of any event depending
only on this intersection differ by \(o(1)\). Indeed couple the
two subsets by adding \(m\) uniformly random sites without
replacement, which hits \(E\) with probability at most
\(m b_0/N\). The reserved and unreserved weights consequently
sum to at most \(1+o(1)\). All other heavy messages were already
covered by the middle estimate. This proves the sharp upper bound.
