# Projected support packing at the first quarter and half successors

The [quarter-rate pencil](quarter-successor-split-pencil.md) at
**447,392,428 errors** must use at least **twelve** distinct exponents
in the union of the two reduced supports. If it uses exactly twelve,
it factors through \(X^2\). Each of the two required
[half-rate pencils](half-successor-pencil-monodromy.md) at
**268,435,457 errors** must use at least **thirteen** exponents.
The latter conclusion holds for every three full fibers at either
degree \(2^{28}\pm1\). These strengthen the
[eleven-degree test](quarter-pencil-frequency-compression.md).
The unrestricted existence questions remain open.

The proof uses the same coefficient array at different projections
onto cyclic quotients. The repeated projection in the
[circulant Hadamard manuscript](https://github.com/openai/math/blob/main/preprints/The-circulant-Hadamard-conjecture-September-23-2026/build/sections/reduction.tex)
motivated this step. No result from that manuscript is assumed.

## Two separation scales

Take coprime polynomials of maximum degree \(m\) with three complete
simple fibers on \(\mu_N\), with \(N\) dyadic and \(2m<N\).
Suppose the exponent set \(E\) contains zero and has gcd one. Write
\(s=|E|\). For nonzero \(u\bmod N\), let \(W\) be the shortest
interval length covering \(uE\) modulo \(N\), and let
\(t=N/\gcd(u,N)\). On each coset \(a\mu_t\), substituting
\(X=aY^u\) and shifting exponents modulo \(N\) gives polynomials
of degree at most \(W\) up to a common monomial on \(\mu_N\).
Each fiber thus gets at most \(Wt/N\) sites there unless it fills
that coset.

First,
\[
                  W/N\ge m/(3(N-2m)).
\]
Indeed there are at most \(2m\) sites in constant cosets by
[coset interpolation](quarter-split-coset-interpolation.md), since
gcd one excludes membership in \(K(X^t)\) by uniqueness of a reduced
pair. If \(3W<N\), summing gives
\(3m\le 2m+3W(1-2m/N)\). Otherwise the bound is automatic for
the degrees used here, all of which satisfy \(3m\le N\).

Second, if \(W<m\), **every** fiber must fill some coset. On a
filled coset the corresponding linear combination of the two rows
vanishes modulo \(X^t-a^t\). If an exponent were alone in its
residue class modulo \(t\), that linear combination of its two
coefficients would vanish. Taking two distinct fibers gives two
independent linear equations, contradicting membership in \(E\).
Hence the projection of \(E\) modulo \(t\) has no singleton class.

Let \(T\) be the largest divisor of \(N\) for which this last
condition holds, allowing 1. Partition \(E\) by reduction modulo
\(T\), with block sizes \(b_1,\ldots,b_r\), each at least two.
Since divisors form a chain, **every** multiplier with \(W<m\)
has \(t\mid T\). Its phases \(ue/N\) modulo one are constant
within each of these same blocks.

## Packing different widths in different directions

Take \(w=124960/1000000\). In the applications
\[
           2w<m/N,\qquad 4w/3<m/(3(N-2m)).
\]
Use the torus of \(s\) coordinates modulo one, divided by simultaneous
translation. Give it probability volume by subtracting one fixed
coordinate. The \(N\) centers \((ue/N)_{e\in E}\) are distinct
by the gcd hypothesis.

Start with vectors \(x\) having minimum zero and maximum below \(w\).
In block \(j\) let \(d_j\) be the range of its coordinates and
\(l_j\) their minimum. For fixed internal differences, choose caps
\(h_j\le w-d_j\) depending only on the ranges. Require
\(0\le l_j<h_j\) and \(h_j+h_k\le4w/3\) for distinct blocks.
The translates of this region by the centers are disjoint.
Indeed the difference of two vectors has range below \(2w\).
If it represented a nonzero center, the second separation rule
would make that difference constant modulo one on each block, hence
constant there as real numbers since \(2w<1\). The two vectors
therefore have the same block ranges and caps. Their difference in
block \(j\) equals the difference of their minima and lies in
\((-h_j,h_j)\). Its total range is below \(4w/3\), contrary to
the first separation rule. The original region itself injects
into the torus quotient by the same range argument and minimum zero.

Initially take \(h_j=\min(w-d_j,2w/3)\). The uncut region has
volume \(s w^{s-1}\), by choosing the coordinate at zero, ignoring
ties of measure zero. Subtracting this coordinate instead of the fixed
one preserves volume by an integral change of basis. If the minimum
is in block \(j\), that block incurs no loss. Each other block
\(k\) excludes precisely the cube in which all its coordinates
are at least \(2w/3\). The retained fraction is thus
\[
         A=\frac1s\sum_j b_j\prod_{k\ne j}(1-3^{-b_k}).
\]

## Six pairs

At \(s=12\) there is one block pattern where this direct estimate
falls short, namely six pairs. We show that no overlap of uncut
regions can have multiplier order \(t\) with exactly this pattern.
Hence for \(s=12\) choose the largest divisor \(T\) with no
singleton and **at least one block larger than two**. This exists
since 1 works. The same packing proof then applies because any
overlap still has \(t\mid T\).

To prove the exclusion, suppose \(W/N<2w\) and reduction modulo
\(t\) gives six pairs. Let \(D\) be the largest divisor of \(N\)
for which members of each such pair remain congruent. Thus \(t\mid D\),
the partition modulo \(D\) is still these six pairs, and one pair
has gap \(v\) with \(\gcd(v,N)=D\). In particular \(D<N\).
The six representatives modulo \(D\) give \(D\) distinct centers
on the quotient torus of six coordinates, since they contain zero
and generate modulo \(D\). These are just the original centers for
multipliers divisible by \(N/D\), with duplicate coordinates removed.
Their nonzero differences have width at least \(4w/3\) by the first
separation rule. Packing uncut regions of width \(2w/3\) gives
\[
           D\cdot 6(2w/3)^5\le1,\qquad D<65536.
\]

For a target, consider its linear combination of the two coefficient
rows at that particular gap pair. At most one target can give two
zero coefficients, since the two individual coefficient vectors
are nonzero. For each other target, every filled \(\mu_t\)-coset
must kill the binomial of this pair, by reduction modulo the coset
vanisher. That nonzero binomial has at most \(D\) roots on
\(\mu_N\) by the gcd formula. Thus even one such target yields
\[
                 m\le W+D < 2wN+65536<m
\]
for the three applications with \(N=2^{30}\). This contradiction
establishes the required exclusion.

The [Lean proof of the projected-pair estimate](../../../ArkLib/Research/ProximityGap/Frontier/QuarterProjectedPacking.lean)
uses translated polynomials of degree at most $W$. It counts the
translations with identically zero polynomial by finding the two terms
of the binomial in a single coefficient. The geometric volume estimate
remains written.

## Endpoint checks

The [rational arithmetic probe](../../../scripts/probes/probe_quarter_projected_packing.py)
enumerates all integer partitions of \(s\) with parts at least two,
discarding six pairs when \(s=12\). It gives these lower bounds
on the sum of volumes of the purported disjoint translates.

| \(N\) | \(m\) | \(s\) | \(Ns w^{s-1} A\) exceeds |
|---:|---:|---:|---:|
| \(2^{29}\) | \(2^{27}-1\) | 2 through 11 | 3.630 |
| \(2^{30}\) | \(2^{28}-2,2^{28}-1,2^{28}+1\) | 2 through 12 | 1.002 |

For the two odd degrees, the gcd of the original support divides
both the degree and the grid size. Indeed dividing all exponents
by their gcd \(b\) gives a map of degree divided by \(b\), and
each grid value of \(X^b\) lifts to only \(\gcd(b,n)\) points.
A full fiber forces \(b=\gcd(b,n)\). Thus \(b=1\) in both odd
cases. For the quarter-rate degree, \(b=1\) or 2, giving the two
rows of the table. In each case the normalized pair has the same
support size and still has three complete simple fibers. The volume
bounds give the asserted necessities.
