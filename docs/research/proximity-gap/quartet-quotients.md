# Four heads with projective data from a small quotient

Let \(H\) be the order-\(n=2^{30}\) subgroup in the second named prime
field. Let \(M=32\) at quarter rate and \(M=64\) at eighth rate. In
both cases put \(s=n/M\), so the dimension is \(k=8s\). We consider
four polynomial pairs \(W_i(X)\), \(0\le i\le3\), of degree below \(k\).
At a site \(x\), a head owns the site if both of its values match the
received pair at \(x\). Let \(I\) sum the four core sizes, counting a
site once per owner.

First assume no three heads are collinear over the rational function field.
Translate by \(W_0\) and form the two-by-three matrix of differences.
Assume the projective point of its three signed maximal minors is
defined over \(\overline{\mathbb F}_p(X^s)\). The rows themselves may
vary across fibers. In particular an arbitrary generically invertible rational
two-by-two matrix on the left is allowed, provided the actual heads
have polynomial coordinates of the stated degrees.

**Theorem.** For every received pair,
\[
                              I\le n+30s-3 .                 \tag{1}
\]
At quarter rate these four heads alone cannot exceed \(2n\) bad labels
before **553,648,128** errors. The [two-rank-drop example](mca-two-rank-drops.md)
attains this error count within the class, since its order-16 quotient
factors through the order-32 one. At eighth rate they cannot
exceed \(2n\) before **679,477,247** errors. At that step one head
must need four, five or six fresh sites per assigned label.
The unrestricted eighth-rate witness works at 679,477,248.
The first-failure restrictions extend to collinear triples under the
same minor hypothesis. If all heads lie on one line, no hypothesis on
the minors is needed. The
numerical conclusions count labels carried by the specified heads.
Other witnesses and larger quotient degrees remain possible.

## Primitive rows and local charges

Write \(Y=X^s\). Clear denominators from the minor point and choose
three relatively prime coordinates in \(Y\). The kernel of that row
over the polynomial ring has a basis \(R_1,R_2\). Indeed the row maps
onto the ring, and the kernel is free over a principal ideal domain.
Append a column mapping to one to see that the two basis rows have
cross product equal to a nonzero constant times the primitive minor
vector. In particular they have rank two everywhere on the finite
line. Choose a basis minimizing the sum of degrees \(a+b=\delta\),
with \(a\le b\). The leading coefficient vectors are independent,
since otherwise subtracting a monomial multiple of the lower row
reduces the sum.

After substitution these are still a basis by the same unit determinant.
The physical difference matrix is
\[
             J(X)D(X)\begin{pmatrix}R_1(Y)\\ R_2(Y)\end{pmatrix},
\]
where \(J\) is the monic gcd of the four polynomial multipliers
and the matrix \(D\) is generically invertible and nowhere zero.
Put \(G=1+\deg J\). Independence of leading vectors gives column
degree bounds \((8-a)s-G,(8-b)s-G\) for \(D\). Thus \(b\le7\) and
\[
               1\le G\le(8-b)s,\qquad
               \deg\det D\le L=(16-\delta)s-2G.
\]

On the \(M\)-site quotient the primitive rows give four planar points,
one the origin. At any site they span the plane, so there can be at
most one repeated pair. Let \(w\) count sites with such a pair.
Each costs one root on each of two face determinants. At a site
without a repeat, at most one triangle can be collinear. Let \(r\)
count these extra sites. The four face determinants are nonzero
polynomials of degree at most \(\delta\). Hence for an integer
\(v=2\delta-w\) we have \(0\le r\le2v\).

Before applying the matrix the maximum core incidence is \(n+ws\).
A root of \(J\) adds at most three. A rank-one point of \(D\)
adds at most one, except at the extra sites where it can add two
by killing the direction of the collinear triple. Thus
\[
\begin{aligned}
 I-n&\le ws+3(G-1)+L+\min(L,rs)\\
    &=(16+\delta-v)s-3+G+\min(L,rs).
\end{aligned}                                                   \tag{2}
\]
Using the first argument, the second argument and their average gives
\[
 I-n\le\min\{(32-v)s-4,\ (24+a+v)s-3,\
              (24+\delta/2-v+r/2)s-3\}.
\]
This proves (1) if \(\delta\le12\) or \(v\ge2\). For
\(\delta=13,14\) it leaves \(v=0\), and \(v=1,r=2\).
There is also \(\delta=14,v=1,r=1\). Here \(a=b=7\). For the
single triple direction \(u\), the nonzero polynomial vector
\(D(X)u\) has degree at most \(s-G\). Replacing the final minimum
in (2) by \(s-G\) proves (1) in this case too.

## A finite obstruction on complete faces

For the remaining cases every face has degree \(\delta\) with distinct
roots on the grid, either a pair equality or an extra collinearity.
We work on the 64th roots, also containing the 32nd roots. Use
\(A,A',B,B',C,C'\) for the six disjoint edge sets, paired by
opposition, and use the same letters for their monic vanishers.
The four face determinants have a nontrivial signed relation. After
absorbing their leading coefficients its four terms are nonzero
multiples of
\[
   ABC R_0,\quad AB'C'R_1,\quad A'BC'R_2,\quad A'B'C R_3 .
\]
Here \(R_i\) contains extra roots on that face. All edge sizes are
at most seven by the nonzero degree-at-most-seven differences.
At the sites of \(A\), cancellation gives a constant ratio between
\(BC'R_2\) and \(B'C R_3\), of degree \(\delta-|A'|\). The same holds
on each of the six edges. Distinct zero sets of positive degree
give the root bound on the number of tests.

We use the [order-64 comparison theorem](mu64-unit-lattice-transfer.md)
to lift each of these ratio equalities to the complex roots. Odd
multiplication of exponents and translation then preserve every
needed comparison. No rank of a large matrix is transferred.
The verifier below supplies the following facts. For a pair of
disjoint endpoint sets of equal size \(m\), consider a third finite,
nonzero level of their monic locator ratio with at least five sites.
There are none for \(m=5,7\). For \(m=9\) there are at most five
tests. For \(m=8\) and six or more tests both endpoints are
antipodally invariant.

At \(v=0\), opposite sizes are equal. Call the three sizes
\(a_1\ge a_2\ge a_3\), so their sum is \(\delta\).
Size seven requires degree at most seven and is impossible.
For six, degree seven excludes \(\delta=13\), and degree eight
forces both signatures invariant at \(\delta=14\).
When both signatures for the largest opposite pair are invariant,
their intersections make the other four sets invariant individually.
The four-term relation then makes \(A/A'\) even, by grouping the
terms containing \(A\) and those containing \(A'\). The coefficients
are nonzero by evaluation at a root of \(B\). Thus all six labels
are invariant. This contradicts odd \(\delta\). For \(\delta=14\)
both primitive rows have degree seven. The sum of each row
with its half-turn is a spline of degree at most six with the same
edge constraints. Such a spline must be zero. Its determinant with
either original row on any triangle containing the origin has degree
at most thirteen and fourteen roots, while the two original rows
are independent on that triangle. Thus both rows are odd, impossible
at zero. It remains to check the largest size five with at least one
noninvariant signature. The two opposite comparisons use the same
endpoint union. The verifier checks the compatible intersections
and disjoint test sets of size five.


## The two extra sites

At \(v=1,r=2\) each of the two extra roots occurs on just one face,
and they are distinct. Write \(a_1,b_1,c_1\) for the sizes of
\(A,B,C\) and use primes for their opposites.

**Both on one face.** Put both extras on face zero. Comparing the four
face degrees gives \(a'_1=a_1+1,\ b'_1=b_1+1,\ c'_1=c_1+1\) and
\(a_1+b_1+c_1=\delta-2\). None of the three unprimed sizes can
be five or six. A six requires degree seven with at least six tests
on one side of its pair. A five requires degree seven with five tests
if \(\delta=13\), and degree nine with six tests if \(\delta=14\).
Thus the sizes are \(4,4,\delta-10\) after permutation. The five
sites of \(A'\) test \(BCR_0\) against \(B'C'\). The five sites
of \(B'\) test \(ACR_0\) against \(A'C'\). For \(\delta=14\) the
same condition holds at the five sites of \(C'\). Index each test
by the union of its five sites with its second endpoint. The union
\(A'B'C'\) is the same in each case. The two or three test sets
would be disjoint within it.

**On two faces.** Put the extras \(x,y\) on faces zero and one
respectively. Now \(a'_1=a_1+1,\ b'_1=b_1,\ c'_1=c_1\) and
\(a_1+b_1+c_1=\delta-1\). As above \(a_1\le4\). Choose \(b_1\ge c_1\).
For \(\delta=13\), the only remaining values of \(b_1\) are 4 and 5.
For \(\delta=14\) they are 5 and 6. Larger values would force degree
seven with at least six tests, or more tests than the degree.

With \(b_1\ge5\), the endpoints for tests at \(B,B'\) are
\[
    (AC'[y],A'C),\qquad (AC[x],A'C'),
\]
where brackets denote linear factors. Deleting one site from each
first endpoint must give the same union of endpoints in both tests.
The first endpoints intersect in \(a_1\le4\) sites, the second
endpoints in \(a_1+1\) sites and each cross intersection has
\(c_1\le b_1\) sites.

If \(b_1=4\), then \(\delta=13\) and all three unprimed sizes are
four. The five sites of \(A'\) test \(BC[x]\) against \(B'C'[y]\).
For the two degree-nine records, try both endpoint orders and each
possible split into two four-sets and the extra point. The ratio of
\(BC'\) and \(B'C\) must be constant at four further sites.

## Finite replay

Fix five tests of a ratio with endpoint size from five through ten.
Translate one exponent to zero. For the largest power of two \(h\)
dividing all differences with odd residual somewhere, odd multiplication
takes another exponent to \(h\). All five exponents are multiples
of \(h\). The verifier retains one lexicographic representative per
affine orbit. For a signed indicator \(v\) of the two endpoints impose
its zero sum, its five test zeros and the equality of the sixteen
primitive chord signatures at the five tests. For each odd \(u<32\)
the signature entry at test \(x\) is
\[
             \sum_{a=0}^{5}\left(v(x+2^a u)+v(x-2^a u)\right).
\]
These equations follow from the order-64 comparison theorem, which
proves vanishing of all the corresponding unit exponents in the
named field.

Reduce the linear equations modulo 257 or 1009. Enumerate every
ternary choice of free coordinates up to sign. Each true indicator
survives, and its entries can be recovered from the residues. Filter
by testing equality of the actual ratios on the 64th roots modulo
2,013,265,921. This is necessary since the complex equalities specialize
there. Save the two endpoints and the whole matching test set in that
field. This may include extra test points. Keeping the entire set
and allowing all affine reindexings always includes the original
five sites. In the final four-site check the degree-nine matching
sets have exactly five sites, so deleting them loses no extra sites.

| Degree | Endpoint and test records | Records with a noninvariant endpoint |
|---|---:|---:|
| 5 | 0 | 0 |
| 6 | 26 | 0 |
| 7 | 0 | 0 |
| 8 | 175 | 1 |
| 9 | 2 | 2 |
| 10 | 289 | 10 |

Both filters visit 4,085 test representatives and 50,570,962 nonzero
free vectors up to sign. For each common-union test above keep all
maps taking the union to its least mask. This retains the action of
its stabilizer. At saturation the verifier compares both endpoint
orders with all images directly. Every required compatibility test
returns zero, including the final 1,587,600 four-site splits.

## From incidence to bad labels

Assign each covered bad scalar to one head carrying its folded
polynomial. A head with core size \(c\) needs at least
\(D=\max(1,t-c)\) fresh sites for each assigned label at \(t\)
required hits. A site outside its core can work for just one scalar,
so this gives at most \(1+\lfloor(n-t)/D\rfloor\) labels per head.
At quarter rate take \(t=31s/2+1\). Even one deficit above one
precludes an overrun. But four unit deficits require
\(I\ge62s\), contradicting (1).

At eighth rate take \(t=47s/2+1\). Two deficits above one already
preclude an overrun, as does one deficit of seven or more. Three unit
deficits and one deficit \(D\le6\) give \(I\ge94s+1-D\).
Hence (1) forces \(D\ge4\). At one fewer error the required incidence
increases by four, exceeding (1) in every case. By monotonicity the
conclusions extend to smaller error counts. Scaling the grid preserves the factorization and the argument. The
theorem concerns scalar polynomial pairs.

## Collinear triples and additional labels

The preceding budget conclusions still apply with at most 209,715,200
extra labels at quarter rate or 11,983,725 at eighth rate. These are
the respective differences from \(2n\) of \(3(e+1)+1+\lfloor e/2\rfloor\)
and \(3(e+1)+1+\lfloor e/7\rfloor\) at the tested counts. Two deficits
above one at eighth rate still leave ample room. Duplicate heads
supply at most three separate populations.

If exactly one triple of distinct heads is collinear over the function
field, translate its first vertex to zero. Write the other two as
\(P V,Q V\) with a coprime polynomial vector \(V\) of degree \(h\).
The multipliers are polynomials by coprimality. The ratio \(P/Q\)
is a ratio of two nonzero face determinants, by taking the determinant
against the transverse head. Thus it factors through \(X^s\). In
lowest terms the pair is \(J(P_0(X^s),Q_0(X^s))\) with coprime
\(P_0,Q_0\) of maximum degree \(m\le7\) and
\(\deg J\le d-h-ms\), where \(d=8s-1\).

There are at most \(2m+6\) roots of \(P_0Q_0(P_0-Q_0)\) on the
quotient. For \(m\le6\) use the degree bound. At \(m=7\) the only
violation would give three disjoint full fibers, excluded by the
degree-seven test above. Within the triple each root of \(J\)
allows at most two excess incidences. Away from them a pair equality
requires one of the indicated quotient roots. The transverse head
meets the line at at most \(d+h\) sites by taking its determinant
with \(V\). Hence
\[
   I-n\le 2\deg J+(2m+6)s+d+h\le 30s-3-h.
\]
This proves (1) also for one collinear triple. At eighth rate it
even excludes the last possible preceding count. Indeed \(4\le D\le6\)
there. Choose two unit-deficit heads of the triple. Its third head
owns at least \(t-6-2d\) sites outside both their cores since two
distinct heads agree together at at most \(d\) sites. At each of
these sites the chosen heads can supply only one fresh label between
them. Their shared direction is nonzero by coprimality. Thus the
four together have at most
\[
       3(e+1)+1+\lfloor e/4\rfloor-(t-6-2d)=2082471939
\]
labels, still below budget with the additional allowance.

Finally suppose all four distinct heads are collinear.
On the union of their cores there is at most one fresh label per
site, and elsewhere at most four. If the union size is \(U\), the
bound is \(4n-3U\). At quarter rate each core has at least \(C=t-1\)
sites in the only relevant profile. Summing
\((w-2)(w-3)\ge0\) over covered sites of multiplicity \(w\) gives
\(6U\ge16C-12d\) by the six pair bounds. Thus at most 1,744,830,457
labels are possible. At eighth rate three cores alone give
\(U\ge3(t-6)-3d\), bounding the number of labels by 1,954,545,700.
Both bounds accommodate the extra labels. This last argument
requires no quotient.

## Reproduction

The [standalone verifier](../../../scripts/probes/probe_quartet_quotients.cpp)
uses integer arithmetic. The order-64 comparison theorem is a separate
input with its own verifier. The projective argument is written.

~~~sh
c++ -std=c++20 -O3 scripts/probes/probe_quartet_quotients.cpp -o quartet
./quartet
c++ -std=c++20 -O3 -DSECOND_FILTER scripts/probes/probe_quartet_quotients.cpp -o quartet2
./quartet2
~~~
