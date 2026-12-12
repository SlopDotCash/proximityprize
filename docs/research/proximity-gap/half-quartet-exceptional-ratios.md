# Reconstructing a punctured half-rate quartet from one private class

At the first named prime, failure at **268,435,457** errors would require the
[paired pencils](four-fiber-quadratic-characters.md) of the
[punctured four-word criterion](first-prime-punctured-four-list.md).
The results below are written proofs in the original field. They give a direct
restriction on each individual witness and a way to recover it from much less
data. They leave existence open.

* With the marks fixed, the **single private set \(U_0\)** determines all
  three remaining labeled classes. Reconstruction takes one cube root per
  site of \(U_0\), interpolation, and a linear solve in at most two
  unknowns, followed by an exact test. There are no orientation guesses.
  In the triple pattern the index 0 belongs to the triple. In the
  missing-edge pattern the missing edge is 23.
* A separate [linear test](#a-linear-test-using-only-the-marks)
  starts from the marks alone. A projected eigenvector of one of four
  explicit matrices would recover every private color directly.
  These matrices have about 1.6 billion columns at production length.
* Every nonidentity rotation of the domain changes the private color or
  marked status of at least **357,913,939**, **357,913,940** or
  **357,913,941** sites in the complete, missing-edge or triple pattern,
  respectively. The last two improve the
  [earlier bounds](half-four-fiber-parity.md) of 268,435,455 and 268,435,456.
* Even if one may exchange the two positions independently in each antipodal
  pair, every rotation other than the identity and negation still changes at
  least **25,565,270** colors when the ratio of the pencils is not even.
  For **all** patterns, including even ratios, the same lower bound holds
  for unordered pairs under all but at most twelve of the reflections
  \(x\mapsto\tau/x\) for each fixed rotation of order at least eight.
* With the marking fixed, all but at most twelve reflections have the following
  property. Two different labeled private partitions differ in at least
  **38,347,919** colors even after the best independent exchanges in their
  pairs. The identical result holds for the antipodal pairing when the ratio
  is not even. At most **512** orientation guesses recover all possible
  labeled partitions from a single unordered record for any of these pairings.

The key to the single-class test is that a product of three different
locators becomes a cube exactly on the known class. At the first prime
cubing is invertible. Taking one derivative at that same class then
separates the only two unknowns left after cube-root interpolation.

The rotation argument instead multiplies two values of a locator on a pair. Its roots now record
the unordered multiplicities. It seems this would lose the orientation.
But at the two occupied targets, the *other* two locators remain nonzero.
Their product ratio sees the order through a cross ratio. If the target moves
between the two positions, switching them changes this quotient. The argument
uses the whole field value at the two sites, whereas the earlier
[character tests](four-fiber-quadratic-characters.md) use residue classes.

## Pencils and notation

Write \(n=4h=2^{30}\). Color a site by \(i\) if it belongs to the private
class \(U_i\), and by a fifth blank color otherwise. Use the markings and
ordering of the paired pencils, with \(F,G\) of degree \(h-1\) and
\(R=F/G\). On the private sites the targets of \(F\) in order are
\(0,\infty,1,R\). Set \(F=A/B\) in lowest terms and use the four
rational functions
\[
  L_0=A,\quad L_1=-B,\quad L_2=A-B,\quad L_3=A-RB.
\]
Write \([v]=X-v\), and \(P_i=\prod_{x\in U_i}(X-x)\).
Then \(L_i=c_i M_iP_i\) for nonzero constants \(c_i\). The table
follows by factoring the three full fibers of each pencil and using
\(A-RB=RB(G-1)\). Here \(\kappa\) is determined by \(R(e)=1\).

| Pattern | Private sizes | \(R/\kappa\) | \((M_0,M_1,M_2,M_3)\) |
|---|---|---|---|
| Complete | \(h-2,h-2,h-2,h-2\) | \([b][c]/([a][d])\) | \([b],[d],[f],[b][f]/[a]\) |
| Missing edge | \(h-2,h-2,h-1,h-1\) | \([b][c]/([a][d])\) | \([b],[d],1,[b]/[a]\) |
| Triple | \(h-1,h-2,h-1,h-1\) | \([c]/[d]\) | \(1,[d],1,1\) |

At most eight sites are marked. Zeros and poles of \(R\) are marked and
\(R=1\) only at marked sites except for at most one additional point
in the missing-edge case. Let \(E\) be the union of the marks and this
possible extra site. Thus \(|E|\le8\).

## One class suffices at the first prime

Let \(O\) be the union of the private sets, known from the marks.
Set \(P=P_0\), \(D=[d]\), and put \(J=[f]\) in the complete pattern
and \(J=1\) otherwise. Write
\[
    A=\alpha M_0P,\qquad B=D Q,\qquad
    u=M_0/D,\qquad v=M_0/(RD).
\]
Here \(Q\) is a scalar multiple of \(P_1\), so \(\deg Q=h-2\).
The three factors below are \(B/D,\ (B-A)/D,\ (B-A/R)/D\).
By the table, they are proportional to \(P_1,\ JP_2/[d],\ JP_3/[c]\),
respectively. Their product is therefore a nonzero constant times
\[
                 Y=\frac{J^2}{[c][d]}\prod_{x\in O\setminus U_0}(X-x).
\]
The named prime \(p=2^{30}(2^{128}+192)+1\) satisfies \(p\equiv2\bmod3\).
Thus there is a unique simultaneous scaling of \(A,B\) for which
\[
            Q(Q-\alpha uP)(Q-\alpha vP)=Y.                      \tag{3}
\]

At every \(x\in U_0\), \(Q(x)^3=Y(x)\ne0\). Over this field the cube
root is \(Y(x)^{(2p-1)/3}\). Interpolate those values by \(Q_0\) of
degree less than \(|U_0|\). Necessarily
\[
                 Q=Q_0+\lambda P
\]
where \(\lambda=0\) in the triple pattern. Differentiate (3) at
\(x\in U_0\), and use the simplicity of the roots of \(P\) to get
\[
     3\lambda-\alpha(u(x)+v(x))
       =\frac{Y'(x)/Q_0(x)^2-3Q_0'(x)}{P'(x)}.                 \tag{4}
\]
The right side uses only the supplied class and marks. The left side
determines the two constants uniquely if a solution exists. Indeed
\(u\) has a simple pole at \(d\), and \(v=[a]/(\kappa[c])\) in the
first two patterns and \(v=1/(\kappa[c])\) in the triple pattern.
Hence \(u+v\) has two distinct poles and degree two. It cannot be
constant on the more than two sites of \(U_0\).

The [Lean proof of cubic uniqueness](../../../ArkLib/Research/ProximityGap/Frontier/HalfQuartetCubicUniqueness.lean)
checks this step by cancellation. With a common denominator $U$ for
$u+v=V/U$ and $uv=W/U$, subtract two cleared cubic identities and
cancel $P$ before evaluating. The theorem `first_prime_unique` assumes
the first field cardinality, $3\ne0$, more than two private sites, the
degree bounds, nonvanishing on the sites and a pole witnessed by
$U(d)=0\ne V(d)$. Its conclusion is uniqueness of $Q,\alpha$. The
translation of a quartet to the cleared identity, the rotation bounds
and the eigenline test below remain written arguments.

Reject inconsistent equations, a nonzero \(\lambda\) in the triple
case, or \(\alpha=0\). Reconstruct \(F=A/B\) and \(G=F/R\), test their
original full fiber and marking conditions, and recover the private
sets from the pole and unit fibers. Every original solution survives
all steps. For an independent final check one can use the
[explicit heads](four-fiber-elliptic-height.md#a-converse-with-finitely-many-local-component-requirements)
and count errors against their coordinatewise majority, selecting the
appropriate correct pair at each double mark and the single correct
head at a triple mark. Thus there is at most one labeled partition
per marked \(U_0\). Arbitrary translations and common rescalings of
the scalar heads are outside this uniqueness statement.

For each marking this leaves at most \(\binom{|O|}{|U_0|}\)
single-class choices and polynomial work per choice, still exponential
at the production length. The single-class proof applies to arbitrary
grids in fields where cubing is bijective and the characteristic
exceeds three, provided \(|U_0|>2\). The order-sixteen controls below
test the actual rank of (4) directly for the smaller classes.

## All four triples give a rotation bound

Fix \(r\in\mu_n\setminus\{1\}\), and write \(m\) for the number of
sites changing color under \(x\mapsto rx\). At most \(2h-4\) nonzero
sites have \(F(rx)=F(x)\). Indeed the comparison determinant vanishes
at zero and infinity and is nonzero since the odd zero fiber cannot be
rotation invariant. The first three private classes thus give \(m\ge h-2\).

For every triple of colors there is a map \(J\) of degree at most
\(h\) taking three distinct constant values on the corresponding
\(U_i\). For triples 012, 013, 023, 123 respectively take
\[
     F,\quad G,\quad \frac{F(R-1)}{(F-1)R},\quad
                   \frac{F-1}{R-1}.
\]
In the missing-edge case \(R=1\) at a private site is possible only
on \(U_0,U_1\), since otherwise the disjoint unit fibers of \(F,G\)
would intersect. The third map is still zero on \(U_0\), and the
fourth has a pole on \(U_1\), even at this possible collision.
Here are the last two maps up to nonzero constants after cancellation,
with \(N=[a][d]\,(R-1)\) of degree at most two in the missing-edge case.

| Pattern | 023 | 123 | Four degree bounds |
|---|---|---|---|
| Complete | \(P_0[e]/(P_2[c])\) | \(P_2[a]/(P_1[e])\) | \(h-1,h-1,h-1,h-1\) |
| Missing edge | \(P_0N/(P_2[c])\) | \(P_2[a]/(P_1N)\) | \(h-1,h-1,h,h\) |
| Triple | \(P_0[e]/(P_2[c])\) | \(P_2/(P_1[e])\) | \(h-1,h-1,h,h-1\) |

No one of these four maps can be rotation invariant. Otherwise
each selected set loses at most \(h-|U_i|\le2\) sites under rotation,
by its constant fiber's degree. Their union then also gains at most
six sites from outside. Off the union, only one private color and
at most eight marked sites remain. Consequently \(m\le6+6+16\),
impossible.

The comparison determinant for each \(J\) vanishes at zero and infinity
and hence has at most \(2\deg J-2\) zeros on the grid. Every unchanged
private site contributes to three of these counts. Thus
\[
  3(|O|-m)\le\sum_J(2\deg J-2).
\]
This gives \(3m\ge n-8,n-6,n-1\) in the three patterns, respectively.

## What one swapped pair forces

Let \(s\) be negation or a reflection \(X\mapsto\tau/X\) with
\(\tau\in\mu_n\). For two colorings define \(\delta_i\) as the sum
over all \(s\)-orbits of the positive part of the difference of the
two counts of color \(i\) on that orbit. Write
\(\delta=\sum_i\delta_i\), including the blank color. It is precisely
the minimum Hamming distance after exchanges within each orbit. Here the
two colorings have the same total for each color, so each \(\delta_i\)
also equals half the sum of the absolute differences.

Compare the original coloring with its rotate, whose color at \(x\) is
the original color at \(rx\). Write \(N_s L=L(X)L(sX)\), and put
\[
  D_i=\frac{N_s L_i}{N_s(L_i\circ r)},\qquad
  \deg D_i\le 2(\delta_i+\nu_i),
\]
where \(\nu_i\) counts the numerator and denominator linear factors of
\(M_i\) together and \(\sum_i\nu_i\le6\).
Indeed in \(N_sP_i/N_s(P_i\circ r)\) the order at each member of a
two-point orbit is the difference in the orbit counts. At a fixed point
it is twice the difference. The common poles at zero or infinity cancel.
The ratio \(M_i(X)/M_i(rX)\) has degree at most \(\nu_i\), and taking
its product over the two arguments at most doubles that degree.

Use column targets \(t_0=(0,1), t_1=(1,0), t_2=(1,1), t_3=(R,1)\).
For two different colors \(i,j\), let \(k,l\) be complementary and set
\[
  w_u=\frac{\det(t_u,t_k)}{\det(t_u,t_l)},\qquad K=w_i/w_j .
\]
For the six choices of \(ij\), the functions \(K\) are among
\(R,1-R,R/(R-1)\) and their inverses, up to signs. If the four
sites \(x,sx,rx,rsx\) avoid \(E\) and have colors \(i,j,j,i\)
respectively, then
\[
  (D_k/D_l)(x)=W(x),\qquad
  W(X)=\frac{w_i(X)w_j(sX)}{w_j(rX)w_i(rsX)}.                 \tag{1}
\]
Indeed the vector \((A,B)\) is proportional to its target at each of
the four sites and the proportionality cancels from the ratio of the
two complementary determinants. Only the left hand side must be
\(s\)-invariant. On the right,
\[
  W(X)/W(sX)=\frac{K(X)K(rX)}{K(sX)K(rsX)}.                  \tag{2}
\]
If \(K(X)K(rX)\) is not \(s\)-invariant, (1) is a proper equation
of degree at most \(2(\delta_k+\delta_l+\nu_k+\nu_l)+\deg W\).
A swapped orbit of the specified unordered type gives one root, by
choosing its member with original color \(i\). For type 02 both
\(w_i,w_j\) may vary, so \(\deg W\le8\). In all other cases at
most one varies and \(\deg W\le4\). These six bounds sum to 28.

Assume this non-invariance for all three choices of \(K\) up to
inversion. There are at most \(6\delta+36+28\) good swapped orbits.
At most \(\delta\) orbits have different color counts, and at most
sixteen meet \(E\cup r^{-1}E\). All other orbits have unchanged
colors pointwise. Consequently
\[
  m\le 2(6\delta+64)+2\delta+32=14\delta+160.
\]
The previous lower bound on \(m\) gives \(\delta\ge25,565,270\).

### When the equations are proper

* For \(sX=-X\), assume \(R\) is not even and \(r\ne\pm1\). If
  \(K(X)K(rX)\) were even then \(T(X)=K(X)/K(-X)\) would satisfy
  \(T(rX)T(X)=1\), hence \(T(r^2X)=T(X)\). Since the dyadic group
  generated by \(r^2\) contains negation, this forces \(T=\pm1\).
  Evenness of \(K\) implies evenness of \(R\). Oddness is also
  impossible. At zero and infinity \(R\) is finite and nonzero, and
  it cannot take the value 1 at both since \(R(e)=1\) and
  \(\deg R\le2\). Thus \(K\) is finite and nonzero at at least one
  fixed point of negation.
* For reflections and \(r\) of order at least eight, each
  \(K(X)K(rX)\) is nonconstant. Otherwise \(K(r^2X)=K(X)\)
  contradicts the degree bound two, by looking at a generic orbit.
  A nonconstant rational function of degree at most four is preserved
  by at most four reflections, since a generic fiber contains all the
  reflected images of its argument. The three functions therefore
  exclude at most twelve reflections in total.

## Uniqueness and explicit reconstruction with fixed marks

Now compare two labeled solutions for exactly the same marking. For
each \(K\), assume \(K^2\) is not \(s\)-invariant. This excludes at
most twelve reflections by the same generic-fiber argument, and for
negation follows from non-evenness of \(R\) as above. Replace the
rotated functions in the denominators of \(D_i\) by the second solution.
The \(M_i\) cancel, so \(\deg D_i\le2\delta_i\).
The swapped-pair calculation gives \(W=K(X)/K(sX)\), non-invariant
and of degree at most four. At most \(6\delta+24\) good orbits swap.
An orbit with a mark cannot swap, since the marks are identical.
At most one other orbit meets an additional collision.
The number of pointwise changes is thus at most \(14\delta+50\).

For distinct private partitions the two functions \(F\) must differ,
since their first three full fibers determine these three private
sets, and the fourth is the remainder. At most \(2h-2\) sites agree
as values of the functions. Identical private colors imply such
agreement, including at target \(R\). There are at least \(n-8\)
private sites, giving
\[
  2h-6\le14\delta+50,\qquad \delta\ge38,347,919.
\]

To reconstruct, form \(N_s P_i\) up to scale from the orbit counts.
For a reflection the zeros determine the polynomial
\(X^{|U_i|}N_s P_i\) up to a nonzero scalar. For negation \(N_s P_i\)
itself is a polynomial. Multiply by the known \(N_s M_i\) in either case.
At a mixed private pair of type \(ij\), the ratio of the two true
norms for \(k,l\) must equal \(w_i(x)w_j(sx)\) or
\(w_j(x)w_i(sx)\). These differ except where \(R(x)=R(sx)\),
since \(K\) is a Möbius function of \(R\). For each of the six
mixed types, one guessed regular orientation fixes the missing scalar
ratio and determines every other regular orientation of this type,
or yields an inconsistency. The proper comparison \(R(X)=R(sX)\)
has at most four roots, hence at most two exceptional two-point
orbits. There may be one more from the additional collision.
This proves the \(2^{6+2+1}\) bound. Test each resulting assignment
by the original two full-pencil identities and the prescribed scale
\(R(e)=1\). This is polynomial work per unordered record, though
there are still exponentially many such records.

[Exact numerical and finite-field checks](../../../scripts/probes/probe_half_quartet_exceptional_ratios.py)
exercise the reconstruction on the three known sixteen-site examples.
Running `python3 scripts/probes/probe_half_quartet_exceptional_ratios.py`
tests all 28, 45 and 165 single-class choices at the respective markings,
recovering the earlier census of one, one and two solutions. The
two-column system has full rank for 27, 42 and 165 choices. The check
also compares the paired reconstruction to exhaustive orientation
search for 50 involutions across those markings.
The inequalities for production are independent of these controls.

## A linear test using only the marks

There is a different way to dispense with the first private class as
input. Each fixed marking gives **four explicit linear systems over
the prime field**, with \(6h\) columns in the first two patterns and
\(6h-4\) in the triple pattern. A solution of the original problem
provides a nonzero vector in one of the systems. Its projective values
at the private sites tell us the entire labeled partition. Checking
the resulting partition by the original pencils and reconstructed
heads gives an exact test. Unlike the single-class method, this one
does not require invertibility of cubing.

The systems use a fourth root to turn the moving cross ratio into
the **fixed** equation \(V^2=U^3+U\). Its ordinary differential
equation under the Cartier operator gives an eigenvalue over the
base field. The following direct coefficient proof avoids any
assumption about the rank of the
[earlier marked elliptic surface](four-fiber-elliptic-height.md).

### The polynomial vector

Let \(p=4k+1\) be prime. In this section write
\(R=N/D\) with coprime polynomials of equal degree \(d_R\) (two or one),
and set
\[
  J=ND,\quad D_0=M_0M_1M_2M_3\prod_{x\in O}(X-x),\quad
  L=3(h-1)-2+2d_R .
\]
All these data depend only on the marks. For a solution with
\(F=A/B\), put \(\Omega=A'B-AB'\) and
\[
  \eta_0=J(A-RB)\Omega,\qquad
  \eta_1=J(A-B)\left(\Omega-\frac{R'}R AB\right).            \tag{5}
\]
These are polynomials of degree at most \(L\). Indeed \(J\) clears
the displayed denominators, the highest coefficient of \(\Omega\)
cancels, and \(R'/R\) has order at least two at infinity.
Require the following linear divisibilities as well.

| Pattern | Divisor of \(\eta_0\) | Divisor of \(\eta_1\) |
|---|---|---|
| Complete | \([b]^2[c][d][f]\) | \([b][d][f]\) |
| Missing edge | \([b]^2[c][d]\) | \([b][d]\) |
| Triple | \([c][d]\) | \([d]\) |

The first divisor column follows from \(JM_3\), and the second
from \(M_2\) and the common factors of \(J\) and \(AB\).

At every private site \(x\) the vector is nonzero, and
\[
  [\eta_0(x):\eta_1(x)] =
  \begin{cases}
     [R(x):1] & x\in U_0,\\
     [1:1]    & x\in U_1,\\
     [1:0]    & x\in U_2,\\
     [0:1]    & x\in U_3.
  \end{cases}                                                  \tag{6}
\]
For the first three rows use the simple zeros of \(A,B,A-B\),
respectively. For the last use
\(\Omega-(R'/R)AB=B^2(F'-R')\) at \(F=R\) and simplicity of
the unit fiber of \(G\). A possible extra root of \(R-1\) in
the missing-edge case belongs to \(U_0\) or \(U_1\). At that
single ambiguous site the prescribed sizes settle the choice.

### The four systems

For polynomials over \(\mathbf F_p\) define
\[
  \mathcal C\left(\sum_j a_j X^j\right)
       =\sum_{i\ge0}a_{pi+p-1}X^i.
\]
Write \((1+s)^{2k}=E_0+sE_1\) with \(s^2=R\), by reducing the
binomial expansion. Apply \(\mathcal C\) separately to each
coordinate. For at least one
\(\lambda\in\binom{2k}{k}\,\mu_4\) the vector in (5) satisfies
\[
 \mathcal C\left(
 J^{4k}D_0^{3k}
 \begin{pmatrix}
   E_0 & R E_1\\
   R^{-2k} E_1 & R^{-2k} E_0
 \end{pmatrix}
 \binom{\eta_0}{\eta_1}\right)=
 \lambda\binom{\eta_0}{\eta_1}.                               \tag{7}
\]
All matrix entries inside the extraction are polynomials. Each term
is a constant times \(N^{4k+j}D^{4k-j}D_0^{3k}\) with
\(-2k\le j\le k\). The only possible finite pole of \(D_0\) is
simple at \(a\), a root of \(D\). Its pole order at infinity is
\(n-4\). Thus each entry has degree at most \((p-1)(L+2)\) and
after multiplication by the vector the degree is at most
\(p(L+2)-2\). Extraction gives degree at most \(L\), proving
the stated size \(2(L+1)\).

### Derivation of the eigenvalue

In the function field with \(s^2=R\), adjoin \(w\) by
\[
    w^4=\frac{AB(A-B)(A-RB)}{(1+s)^2}
        =\frac{c_0 D_0}{(1+s)^2}
\]
for a nonzero field constant \(c_0\), using the locator table.
Here \(c_0\) denotes the scalar of the whole product.
The substitution
\[
       U=\frac{w^2}{AB},\qquad V=\frac{w(A+sB)}{AB(1+s)}
\]
gives \(V^2=U^3+U\) because
\((A+sB)^2=(A-B)(A-RB)+AB(1+s)^2\).
Logarithmic differentiation, using \(2ss'=R'\), gives
\[
        \frac{U'}V=\frac{\eta_0+s\eta_1}{2J(1+s)^2w^3}.
                                                                    \tag{8}
\]
In particular this is nonzero by (6) and the independence of
\(1,s\) over the rational function field, since \(R\) has simple
zeros.

The map to the fixed elliptic curve has degree \(n-6\) in the
complete case and \(n-4\) in the other two. Indeed
\[
      U^2=\frac{(F-1)(F-R)}{F(1+s)^2}
\]
on the base \(s^2=R\). Its poles from \(U_0,U_1\) have total
degree \(2(|U_0|+|U_1|)\). To see the excess, the remaining
factor apart from \(P_2P_3/(P_0P_1)\) and a constant is
\([f]^2/([a][d]\,(1+s)^2)\), \(1/([a][d]\,(1+s)^2)\), or
\(1/([d]\,(1+s)^2)\) respectively. The poles over the poles of
\(R\) cancel. The zeros of \(1+s\) give two extra pole orders
at \(e\) in the complete and triple patterns, and four orders
in the missing-edge pattern. In the last case the second zero
can be double-counted at \(e\), at infinity, or over another
site, including an existing pole. The powers at infinity of the
remaining linear factors and private locators cancel. Finally
\(w\) has degree four over the base by a simple private valuation,
and the function \(U^2\) on the elliptic curve also has degree
four. Comparing the two towers proves the assertion.

For the coefficient step, expand every expression at \(X+T\) in
the function field, taking the branches of \(s,w\) with the specified
constant terms. These series exist recursively since the respective
derivatives \(2s,4w^3\) are nonzero. Let \(\mathcal D\) take the
coefficient of \(T^{p-1}\). It kills derivatives and commutes with
multiplication by a \(p\)th power, since up to this order only the
constant term of such a power contributes. For a polynomial \(f\)
over the base field, \(\mathcal D(f)=\mathcal C(f)^p\), by writing
each monomial as \((X^i)^p X^j\) with \(0\le j<p\). Also
\(\mathcal D(U^{p-1}U')=(U')^p\). Indeed subtract the constant
term from \(U(X+T)\) and expand. Every term involving a power
below \(p-1\) of the difference times its derivative integrates
termwise, while the last term contributes precisely \((U')^p\).

Now
\[
  \frac{U'}V = V^{-p}(U^3+U)^{2k} U'.
\]
Of the powers \(U^{2k+2j}\) only \(j=k\) has exponent
\(-1\bmod p\). Thus
\(\mathcal D(U'/V)=\binom{2k}{k}(U'/V)^p\).
Write the denominator on the right of (8) as \(B_*\).
Multiplying its numerator by \(B_*^{p-1}\) gives
\[
    c_0^{3k} J^{4k}D_0^{3k}(E_0+sE_1)(\eta_0+s\eta_1).
\]
Replace the remaining odd power of \(s\) by \(s^p R^{-2k}\).
Taking \(\mathcal D\) and comparing coefficients of \(1,s^p\)
gives exactly (7) with \(\lambda=c_0^{-3k}\binom{2k}{k}\).

### Finite controls and the open rank question

[The exact checker](../../../scripts/probes/probe_half_quartet_cartier.py)
constructs the four matrices and verifies (5)–(7) on all three
sixteen-site examples. It then varies the last marked site over all
possibilities, keeping the remaining marks fixed, and enumerates
the projective eigenlines satisfying the indicated divisibilities.

| Pattern | Markings | No eligible eigenline | Eigenlines | Survive (6) and sizes | Pass pencils |
|---|---:|---:|---:|---:|---:|
| Complete | 9 | 5 | 6 | 2 | 2 |
| Missing edge | 11 | 4 | 316 | 1 | 1 |
| Triple | 12 | 1 | 36 | 3 | 3 |

Eigenvalue existence alone is insufficient. For instance in the
complete control the last mark 14 gives one eigenline but no
partition passing the color and size tests. Conversely absence of
eligible eigenlines really excludes a marking without supplying
any private set. In the production problem one would need to rule
out the required colored eigenlines uniformly over the markings,
or find one passing the full test. The matrix sizes there are
1,610,612,736 and 1,610,612,732. The polynomials inside the
coefficient extraction have much higher degrees still. This proof
does not determine those ranks.
