# A Cauchy matrix test before labelling the three fibers

Let \(S\) be any \(3m\) distinct finite sites in a prime field
of characteristic \(p>6m\). We test whether they are the union of
three complete simple fibers of a degree-\(m\) rational map \(F\).
This includes the [first undecided quarter-rate count](quarter-successor-split-pencil.md),
with \(m=2^{28}-2\). The test can prescribe the entire set of
source points of **even local degree** of \(F\). The general
existence question on the production domain remains open.

Let \(B\) be a squarefree monic polynomial of degree \(b\le2m-2\)
with no roots in \(S\). Take as prescribed points its geometric
roots together with infinity if \(b\) is odd. Every possible set
for a map over the prime field has this form, since the ramification
sum is \(2m-2\). Form the matrix
\[
 M_B(i,j)=
 \begin{cases}
 (i-j)^{-1}&i\ne j,\\
 B'(i)/(2B(i))&i=j
 \end{cases}
 \qquad(i,j\in S).
\]
Such a map exists **if and only if** the following two conditions
hold for some vector \(v\) over the prime field with every entry
nonzero.

1. \(M_Bv=0\) and \(\sum_{i\in S}i^j v_i=0\) for
   \(0\le j<\lceil b/2\rceil\).
2. The function \(G(X)=-\sum_{i\in S} B(i)v_i^2/(X-i)\)
   has two distinct geometric target values all of whose preimage
   multiplicities are divisible by three.

The second condition is a test on the single function given by the
first. For example, one can check the fibers of its branch values by
factoring binary forms. Scaling \(v\) has no effect on the decision.
When all local degrees are odd, \(B=1\) and the first test is simply
a skew Cauchy kernel on the union. A successful test requires a
nonzero kernel. Its dimension has the parity of \(3m\), since an
alternating matrix has even rank. Thus a successful test requires
dimension at least two when \(m\) is even, as at the designated
successor. For odd \(m\) dimension one is possible, for example
when \(m=1\) and the three sites are distinct.
The test for a given \(B\) does not require a trial partition.
Enumerating all possible \(B\) can still be costly.

## Proof

Normalize the three targets of \(F\) to \(0,1,\infty\).
The cubic
\[
 V(Z)=Z-1/Z-1/(Z-1),\qquad
 V'(Z)=\left(\frac{Z^2-Z+1}{Z(Z-1)}\right)^2
\]
has precisely two ramification points, each of index three. Its poles
are simple, at the three normalized targets. Put \(G_0=V(F)\).
It has simple poles exactly at \(S\), local degrees of the same
parity as \(F\), and is regular at infinity. Thus
\(G_0'=c B f^2\) with \(c\) a nonzero field constant and \(f\)
rational over the prime field. Indeed the finite orders after
division by \(B\) are even, since differentiation reduces a local
order by one at a finite nonpole and gives double poles at \(S\).
Consequently \(f\) has simple poles exactly at \(S\) and vanishes
to order at least \(1+\lceil b/2\rceil\) at infinity.
Write \(f=\sum_{i\in S}v_i/(X-i)\). Expanding at infinity gives
the moment conditions. At \(i\), the coefficient of \((X-i)^{-1}\)
in \(B f^2\) equals \(2B(i)v_i(M_Bv)_i\). It vanishes because
\(B f^2\) is a derivative. Comparing double pole terms gives
\(G_0=cG+\text{constant}\) by partial fractions, proving necessity.

Conversely the same expansions show that \(G'=B f^2\), since the
difference has no finite poles and vanishes at infinity. In particular
the even local degree sites of \(G\) are exactly the prescribed ones.
Sending the two special target values to zero and infinity gives a
rational function whose divisor is divisible by three, so over the
algebraic closure it is \(F^3\) for a rational function of degree
\(m\). The cube map has odd local degrees, so \(F\) has the prescribed
parities. The simple pole fiber of \(G\) gives three complete
simple fibers of \(F\) on \(S\). These fibers also define a
pencil over the prime field. Normalize their targets to zero,
infinity and one. The resulting rational function is a ratio
of two prime-field monic locators times a constant determined
by evaluation at any site in the third fiber, hence also in
the prime field. This proves the converse.

In particular every pencil with no even local degrees has
geometric monodromy contained in the alternating group, as each
inertia generator is then a product of odd cycles. The converse
need not be assumed. For a reconstructed map the full sign
condition is that every target fiber contain an even number
of prescribed sites, since inertia permutations generate the
geometric group up to conjugation.

## A uniform dimension bound for every local parity profile

Write \(k\) for the dimension of the linear space in condition 1,
including vectors with zero entries. Then
\[
                  k(k+\lceil b/2\rceil)\le 3m .
\]
Thus at the first undecided degree the test uses at most **28,377**
linear parameters for any fixed profile, and at most **two** for
\(b=2m-2\), the case of simple ramification at finite points.
In the latter case scaling leaves at most one projective parameter.
The bound applies also to a profile that cannot actually occur.

Indeed let \(L\) be the monic locator of \(S\) and map each vector
injectively to \(U=Lf\). The moment equations give
\(\deg U\le d=3m-1-\lceil b/2\rceil\). At each \(i\in S\) the
Cauchy equations give
\[
 U'(i)=\left(\frac{L''(i)}{2L'(i)}-
               \frac{B'(i)}{2B(i)}\right)U(i).
\]
This follows by expanding \(f=U/L\) at \(i\) and holds also for
\(v_i=0\). For \(k>0\) take the ordinary Wronskian of a basis of
these polynomials. At every site the sorted orders of an adapted
basis are at least \(0,2,3,\ldots,k\), since a zero forces a double
zero. The Wronskian therefore vanishes to order at least \(k-1\).
By choosing a basis of distinct degrees, the Wronskian is nonzero
and of degree at most \(k(d+1-k)\). The leading coefficient uses
the Vandermonde determinant of the degrees, all below the
characteristic. Hence \(3m(k-1)\le k(d+1-k)\), proving the bound.

For nonzero marked sites, [Lean verifies the three-column Wronskian](../../../ArkLib/Research/ProximityGap/Frontier/CauchyJetRank.lean) excluding three distinct pivot degrees when the polynomial degree is at most $2m+1$ and the field characteristic is larger. The general dimension formula and the conversion of Cauchy vectors to jets above are written. For further restrictions see the [line argument](quarter-cauchy-lines.md), [eight-parameter refinement](quarter-cauchy-eight.md), [three-partition refinement](quarter-cauchy-three.md) and the stronger [interpolation uniqueness theorem](quarter-partition-interpolation.md).

## All 11,440 unlabelled unions over sixteen quotient sites

Here is an application at the first named prime and actual length
\(2^{30}\), for the degree \(m=3\cdot2^{26}\) of the
[known cubic attack](quarter-three-heads-32-fibers.md#attainment).
Set \(r=2^{26}\) and take **any** nine-element subset
\(A\subset\mu_{16}\). Let \(S\) be its entire inverse image
under \(X\mapsto X^r\). Every pencil realizing this union has
an even local degree **somewhere other than zero and infinity**.
There is no assumption that the three individual labels descend.
The statement is nonvacuous since the known attack realizes one of
these unions. This application concerns the cubic attack degree,
not the larger first-undecided degree.

The only prescribed polynomials to exclude are \(B=1,X\).
Multiply the matrix rows by \(2i\) and decompose vectors by
the characters of \(\mu_r\), using \(v_i=i^j a_{i^r}\)
for \(1\le j\le r\). In the constant-polynomial case the
block on this character is
\[
 N_A(j)_{x,y}=
 \begin{cases}
  2r y/(x-y) &x\ne y,\\
  2j-r-1 &x=y .
 \end{cases}
\]
Indeed for \(i^r=x\ne y\) one has
\(\sum_{u^r=y} u^j/(i-u)=r y i^{j-1}/(x-y)\)
by geometric summation. For the same orbit the sum
\(\sum_{1\ne z\in\mu_r} z^j/(1-z)\)
equals \(j-(r+1)/2\), by pairing inverses at \(j=0\) and
taking consecutive differences. For \(B=X\) the diagonal rises
by one, giving \(N_A(j+1/2)\).

The [finite check](../../../scripts/probes/probe_quarter_cauchy_all.py)
finds no root of \(\det N_A(j)\) for integer \(1\le j\le r\)
and precisely one simple root of \(\det N_A(j+1/2)\) there,
at \(j=r/2\). Scaling \(A\) preserves the matrix and inversion
transposes it, reducing to 375 representatives. The computation
interpolates the degree-nine determinant, takes its gcd with
\(X^p-X\), and verifies a complete list of distinct prime-field
roots by direct evaluation and degree comparison. It also checks
the derivative at the shifted root. Thus \(B=1\) is excluded.
For \(B=X\) any possible vector has \(v_{\zeta i}=\zeta^{r/2}v_i\)
for \(\zeta\in\mu_r\), forcing \(G(\zeta X)=G(X)\) by the
partial fraction formula.

After a target coordinate change \(G=F^3\), so
\(F(\zeta X)/F(X)\) is a cube root of unity. Its order also
divides \(r\), hence \(F=W(X^r)\) for a cubic \(W\).
This cubic must have odd local degrees, including at zero and
infinity. To see the last assertion, the action on the square
root \(f\) is needed. At zero the expansion of \(f\) has
exponents congruent to \(r/2-1\pmod r\), since
\(f(\zeta X)=\zeta^{r/2-1}f(X)\). Therefore \(G'=X f^2\)
gives local degree \(r\bmod 2r\) at zero. The same congruence
holds at infinity by the Laurent expansion there, since the
exponents of \(G'\) are \(r-1\bmod 2r\). Both points are
regular for \(G\), and the cubic target map has odd local
degrees. Dividing out the source degree \(r\) proves the claim.

A cubic with all local degrees odd has exactly two index-three
points by Riemann–Hurwitz. It is equivalent to a cube map and
has a deck projectivity of order three preserving the nine sites.
The [seven-match theorem](six-dyadic-projective-matches.md)
on \(\mu_{16}\) applies since \(p>2^{16}\). Such a projectivity
must lie in the dyadic dihedral group, which has no element of
order three. This contradiction completes the proof.
