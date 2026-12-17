# Alternating monodromy for outer degree five or six

In the [partial-fiber setting](quarter-partial-concentration.md), suppose
the outer degree \(s\) is five or six. Divide the inner map \(T\)
by its full group of scaling and scaled reciprocal symmetries, of
order \(\delta\). Write \(T=W\circ U\), with \(U\) the quotient
map of degree \(\delta\) and \(q=m/\delta=\deg W\).
Then the geometric monodromy of \(W\) on its sheets is **alternating
or symmetric**. This holds over the full interval
\(\Delta\le D_*=10179211\) without a squarefree degree or a
classification of primitive groups. This result is a written necessary
condition on a possible reduction of an MCA failure. It does not
exclude an indecomposable full pencil.

The integer \(x=K-sm\) satisfies \(0<x\le D_*/3\).
The power of two \(\delta\) divides \(x\), and
\(x/\delta\equiv K/\delta\pmod s\). Thus
\(\delta\le2^{20}\), since at \(2^{21}\) the least possible
residues are 3 and 2 respectively. Consequently \(q\ge42\).
For \(s=5\), if \(\delta=2^{20}\) then \(q=51\).
If \(\delta=2^{19}\) then \(q=102\), and any smaller
\(\delta\) gives \(q>102\).

The quotient source is a projective line by Lüroth. There is exactly
one component of \(T(X)=T(Y)\) beyond the \(\delta\) symmetry
graphs by the [individual degree floor](quarter-partial-concentration.md#counting-on-individual-components).
This component maps onto all off-diagonal components of
\(W(u)=W(v)\), by lifting a generic pair through \(U\).
Thus the off-diagonal curve of \(W\) is irreducible and its
monodromy is doubly transitive.

## The inertia budget

For each geometric branch value of \(W\) take an inertia generator
\(g\) of order \(d\), and include each nonidentity power with weight
\(1/d\). Let \(u\) count its moved sheets. Write \(Z=\sum w u^2\).
The quantity \(Z\) is integral. For each inertia group include the
identity with zero contribution, and expand \(u^2\) as
\(q^2-2q(q-u)+(q-u)^2\). The averages of the last two fixed-point
counts are the numbers of orbits on letters and on ordered pairs.
Averaging over each cyclic inertia group gives
\(\sum w u=2(q-1)\) by Riemann–Hurwitz. The canonical degree on
the ordered distinct-pair curve of \(W\) is
\[
 -2q(q-1)+\sum w\big(q(q-1)-(q-u)(q-u-1)\big)
       =2(q-1)^2-Z.
\]
Its pullback to the remaining pair curve of \(T\) has degree
\(\delta^2\), as every ordered pair of distinct blocks lifts in
all possible ways. Adjoining one coordinate through \(U\) adds
at most \((q-1)(2\delta-2)\) to the ramification degree, and
adjoining the other adds at most \(\delta(q-1)(2\delta-2)\).
Indeed the corresponding base map to the quotient line has degree
\(q-1\) and then \(\delta(q-1)\), and tame base change gives
at most that degree times the original ramification. Locally
the contribution from indices \(e,f\) in the original map and
base change is \(e-\gcd(e,f)\le f(e-1)\).
Thus the upstairs canonical degree satisfies
\[
 G\le \delta^2(2(q-1)^2-Z)+4\delta(\delta-1)(q-1)
   =(m-\delta)(2m+2\delta-4)-\delta^2 Z .
\]
The partial-fiber Wronskian before using the bidegree genus upper bound
gives \((sm-8x-6y-12)(m-\delta)\le3G\).
In particular
\[
 \frac{3\delta Z}{q-1}\le(6-s)m+6\delta+8x+6y .            \tag{1}
\]

## An elementary minimum support estimate

Suppose a doubly transitive group of degree \(q\ge42\) does not
contain the alternating group. Let \(g\) move the minimum positive
number \(t\) of letters, with support \(A\). Then \(t\ge4\).
A transposition yields all transpositions by double transitivity.
For a three-cycle the triples supporting its conjugates cover all
pairs. Their cycles generate the alternating group. Indeed start
with one triple and grow a set on which the full alternating group
has been generated. A triple meeting it twice adds a letter by
conjugation and inversion, which give both orientations on every
pair from the set. If a triple meets it once, conjugate it by an
even permutation moving the intersection letter within the set.
The product of one triple cycle with the inverse of this conjugate
is a triple cycle meeting the set twice, so growth can continue.

Let \(h\) be a uniformly random conjugate of \(g\) with support
\(B\), and \(I=|A\cap B|\). The commutator moves at most
\(3I\) letters, by counting where \(gh\) and \(hg\) differ.
Condition on one \(a\in A\) belonging to \(B\). Then
\(\mathbb E I=1+(t-1)^2/(q-1)\) and
\(\Pr(ga\in B)=(t-1)/(q-1)\). When \(ga\notin B\)
the elements do not commute. Otherwise \(I\ge2\). Thus
\[
 t(q-t)\le3(q-1+(t-1)^2-2(t-1)),\qquad
 (t-3)(q-4t)\le6.
\]
This gives \(t\ge q/4\) since for \(4\le t\le9\) the product
at \(q=42\) already exceeds six, and for \(t\ge10\) a positive
integer \(q-4t\) is impossible.

For \(q\ge102\) one has the stronger \(t>27q/100\).
Return to the unconditioned distribution, putting
\(\alpha=t/q\), \(r=(t-1)/(q-1)\), \(\mu=t^2/q\).
Double transitivity gives \(\mathbb E I=\mu\),
\(\operatorname{sd} I=\sigma=t(1-\alpha)/\sqrt{q-1}\).
The commutator moves at most
\[
 3I-|A\cap B\cap g^{-1}B|-|A\cap B\cap h^{-1}A|.
\]
Indeed outside the intersection the only possible discrepancies
are in \(A\setminus B\) sent into \(B\) by \(g\), or symmetrically
in \(B\setminus A\). Each subtracted term has mean \(\mu r\)
by double transitivity, counting a moved letter and its image.
On the commuting event \(C\) both terms equal \(I\).
Writing \(c=\Pr(C)\), we have
\[
 \mu c-\sigma/2\le\mathbb E[I\mathbf1_C]\le\mu r,\qquad
 t(1-c)\le\mu(3-2r)-\mathbb E[I\mathbf1_C].
\]
The first lower bound uses Cauchy–Schwarz and
\(c(1-c)\le1/4\). Eliminating \(c\) gives
\[
 1\le 3\alpha+(1-3\alpha)r+
             \frac{1-\alpha}{2\alpha\sqrt{q-1}} .
\]
If \(1/4\le\alpha\le27/100\), this is at most
\(4\alpha-3\alpha^2+(1-\alpha)/(20\alpha)\), increasing
there by differentiation and less than one at \(27/100\).

## Applying the minimum support bound

Every nonidentity inertia power moves at least \(t\) letters,
so \(Z\ge2t(q-1)\). For \(s=6\), (1) would give
\(3m/2\le6\delta+8x+6y\le6\cdot2^{20}+3D_*\),
impossible since \(6m\ge K-D_*/3\).
For \(s=5\) and \(q\ge102\), it gives
\[
 \frac{31}{250}K < 3D_* -\frac{219}{250}x+6\delta
              \le3D_*+\frac{1281}{250}2^{19},
\]
again impossible.

## The residual degree 51

Here \(s=5\) and \(x=\delta=2^{20}\).
We have \(t\ge13\), and there is no element of order 13
moving 13 letters or of order seven moving 14 letters. To see
this, take that element in place of \(g\) in the conditional
intersection argument. The expected intersection is at most
\(1+13^2/50<5\). But if the elements commute their nonempty
intersection is a union of cycles of length at least seven,
and if they do not commute its size is at least \(13/3\),
hence at least five. Therefore \(t\ge14\), and every element
moving exactly 14 letters is an involution. Indeed any nonidentity
power of such an element still moves all 14 letters, so all
nontrivial cycles have the same length dividing 14, and an order
divisible by seven was just excluded.

Equation (1) gives a strict bound on the weighted excess
\[
 \sum w u(u-14)=Z-1400
 \le \frac{50}{3}\left(51+6+8+\frac{3(D_*-3\delta)}{\delta}\right)
      -1400 <19 .
\]
A branch with a 14-letter involution has index seven and costs
zero. All other branches cost at least ten. Indeed for an
involution moving at least 16 letters the cost is at least 16.
For order \(d\ge3\) with no 14-letter power the cost is at
least \(15(d-1)/d\). With a 14-letter power, only the unique
involution can have this size, and \(d\ge6\) since the square
of an order-four permutation moves a multiple of four letters.
Hence the cost is at least \(15(d-2)/d\).

Since the indices sum to 100, exactly one branch has positive
cost. Its index \(J\) is 2 modulo seven. It cannot come from an
involution, since the only positive cost below 19 there is 16
with index eight. For order \(d\ge3\), we have
\(J\ge10\) by the preceding counts of powers, and the cost
is at least \(J-14/6\). Thus \(J=16\). Its generator moves at
least 17 letters, as the index is the number moved minus the
number of nontrivial cycles. All generators contribute an extra
at least \(34\varphi(d)/d\) above the bound \(J-14/6\).
There are at most six distinct prime divisors of \(d\), since
their sum is at most 51 by assigning each prime to a cycle of
length divisible by it. The first seven primes sum to 58. Thus
\(\varphi(d)/d\ge\prod_{p\le13}(1-1/p)>1/6\).
This forces cost at least \(16-14/6+34/6>19\), the last
contradiction.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterPartialMonodromy.lean) checks the arithmetic of the expectation and inertia estimates. The group and curve arguments remain written.
