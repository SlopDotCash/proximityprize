# The optimal six-pair construction on sixteen fibers

On the second designated prime put \(n=16s=2^{30}\), \(k=8s\).
Fix **any six** polynomial pairs of the following form, with each
component of degree below \(k\). The pairs are
\[
  H_i(X)=A(X)+J(X)\big(U(X)P_i(X^s)+V(X)Q_i(X^s)\big),\qquad 0\le i<6.
\]
Here \(A,P_i,Q_i\) are pairs and \(J\) is a scalar polynomial.
Both scalar multipliers \(U,V\) have degree below \(s\) and no common
zero on the coset. Their ratio \([U:V]\) takes each projective
value at most \(g\) times on the coset. Assume
\[
  g\le2048,\qquad g=1\ \text{or}\ m=\max(\deg U,\deg V)\ge3g.
\]
This includes \((1,X)\), every odd power step \((1,X^h)\)
with \(0<h<s\), and arbitrary injective rational maps represented
in the degree range. The two quotient pairs \(P_i,Q_i\) may vary independently. There
are no prescribed equality sets, directions, degrees of the common
factor or choices of receiver. Permit any number of fresh hits per
label. The earliest error count where more than \(2n\) different
bad scalars can have witnesses given by the corresponding folds
of these six pairs is **369,098,752**. This includes every coset
and every positive width, with the same \(J,U,V\) in all components.
The [six septics](septic-half-mca.md) give attainment.

This proof excludes changes to the seed pairs themselves, in
addition to the changes of mixing and common roots. The result
is independent of the [rational substitution test](septic-substitutions.md)
for a fixed seed. The [sampling and plane argument](septic-all-heads.md)
removes the six-head restriction. The unrestricted benchmark remains open.

## Near equality in all triangle determinants

Normalize to the subgroup. Suppose the previous step, with
\(t=21s/2+1\) required hits and \(e=n-t\) errors, admits **more than**
\(63s/2\) distinct bad labels of this form. This stronger
exclusion leaves room for the sampling loss in the companion proof.
For each label choose a witnessing fold of one
pair. Let \(c_i\) be the number of sites where both components of
that pair match the two received words. These are the core sites.
Outside this core the label needs at least \(\max(1,t-c_i)\)
fresh hits. A site is fresh for at most one label on that pair.

One pair therefore carries at most \(e+1\) distinct labels, or
at most \(1+\lfloor e/2\rfloor\) if \(c_i<t-1\). Five times the
first bound plus the second is less than \(63s/2\). Thus the six pairs
are distinct and \(c_i\ge21s/2\) for each.
Six collinear pairs over the
rational function field are impossible. Indeed every site in some
core can supply at most one fresh label, since all differences
there are proportional. If \(u\) sites lie outside all cores then
\(n+5u>63s/2\), giving \(u>31s/10\). At a covered site with
\(a\) core matches, charge \(\binom a2\ge4a-10\) equal pairs.
This gives
\[
      4\sum_i c_i-10(n-u)\le15(k-1),                        \tag{1}
\]
which is impossible.

Subtract pair zero from all six pairs and from the receiver. Write \(V_i=(P_i,Q_i)\) for the four quotient
coordinates of the differences. Their maximum degree \(D\le7\)
satisfies
\[
                 \deg J\le(8-D)s-1.
\]
The coefficient blocks starting at \(as\) are disjoint and \(U,V\)
are linearly independent, so the degree bound follows from the differences. For an index set
\(T\), put \(\mu_{T,j}\) equal to the largest multiplicity of
a value among \(V_i(z^j)\), \(i\in T\), with \(z\) a primitive
sixteenth root. Put \(R_T=\sum_j(\mu_{T,j}-1)\).

For a set of size \(r=3,4\), outside common roots each pair of
different quotient values can become equal at at most \(g\) physical
sites in its fiber. Equality requires one projective ratio. Thus
\[
 \sum_{i\in T} c_i\le n+sR_T+
               (r-1)\left(\deg J+16g\binom r2\right).      \tag{2}
\]
Any nonzero affine minor on \(T\) of size \(r-1\), formed by
subtracting one vector and choosing \(r-1\) coordinates, has
degree at most \((r-1)D\). It vanishes to multiplicity at least
\(\mu_{T,j}-1\) at \(z^j\), by subtracting a row of the repeated
block from the others. Hence \(R_T\le(r-1)D\) if the vectors
are affinely independent over the quotient function field.

For \(r=4\) the bounds contradict (2). For any independent
triple they force \(R_T=2D\). Thus all the vectors lie in an
affine plane over the function field. There is an independent
triple because the physical pairs are noncollinear. For that
triple all nonzero two by two minors are **constant multiples**
of one polynomial of degree \(2D\), since their required roots
already exhaust the degree. Project onto two coordinates with
a nonzero minor. By Cramer's rule the remaining two difference
coordinates are linear combinations of these with constant
coefficients. These same combinations work on the entire plane.

In particular the \(V_i\) are given by pairs \(p_i\) of degree
at most \(D\) in a fixed two-dimensional direction space. Up to a
common translation the physical heads are
\(J(X)M(X)p_i(X^s)\) for one two by two matrix \(M\)
whose entries are linear combinations of \(U,V\), with determinant
not identically zero. If \(M\) is a scalar polynomial times a
constant matrix, absorb that scalar in \(J\). The new factor still
satisfies \(\deg J\le(8-D)s-1\), since an invertible constant
matrix preserves the maximum degree of the vectors. Otherwise \(M\)
has degree \(m\), since cancellation of the leading term restricts
the entries to a one-dimensional space. Whichever row has degree
\(m\), its leading coefficient acts nontrivially on some leading
degree-\(D\) vector of the \(p_i\). Indeed the leading vectors
of the two chosen differences are independent by degree saturation.
Thus \(\deg J\le(8-D)s-m-1\) in the nonscalar case.
The determinant then vanishes at at most \(2g\) grid sites, by the
quadratic in \([U:V]\).

## A common majority value on every repeated fiber

Call a noncollinear triple of quotient pairs a basis. Define a local order by
\[
  o_T(x)=2\,\mathrm{ord}_x J+\mu_{T,j}-1+
                    \min(2,\mathrm{ord}_x\det M),\quad x^s=z^j .
\]
This is the order of the physical determinant, truncating just its
matrix factor at two. Indeed the quotient minor has exactly the
required roots and the power substitution is unramified. If \(h_T(x)\)
counts the core matches in \(T\), then \(1+o_T(x)-h_T(x)\)
is nonnegative by row subtraction, also when the truncation acts
since \(h_T(x)\le3\).

Summing over sites, the deficit is at most \(s/2-2\), since the
physical determinant has degree at most \(2(k-1)\). In the nonscalar
case with \(g>1\) it is at most
\[
  n+2((8-D)s-m-1)+2Ds+4g-3(21s/2)
          \le s/2-2-2g.
\]
Here the matrix term was charged at most \(2\) on at most \(2g\)
sites. On any fiber the zero-deficit sites of two bases thus
intersect in at least four sites, or at least \(4+4g\) in this
last case.

Whenever a pair has equal values on a quotient site, extend the
pair to a basis. This is possible since the points are distinct
and noncollinear over the function field. At roots of \(J\) that
basis has positive deficit, because \(o_T\ge3\). Its zero-deficit
sites consequently have a **regular** site in common with those of
every other basis, after dropping the at most two singularities
of \(M\) when \(g=1\), or \(2g\) otherwise. At this site the
receiver matches the repeated value and both bases have exactly
their raw maximum number of matches. In particular there is just
one repeated value on the quotient site. For its index set \(A_j\)
we have for every basis
\[
                         |A_j\cap T|=\mu_{T,j}.            \tag{3}
\]
Thus the complement of \(A_j\) is collinear.

Let \(b\) count the blank quotient sites with no repeated value.
Let \(q_i\) count memberships of \(i\) in the sets \(A_j\).
From (3) the sum of \(q_i\) over any basis equals \(16-b+2D\).
The largest possible raw total on the quotient is
\(a=b+\sum_i q_i\). At most \((8-D)s\) physical sites can be
common roots or singularities, and at each the increase over
the raw maximum is at most five. Hence
\[
                         63\le a+5(8-D).                 \tag{4}
\]

## Excluding five or four collinear points

Here is a consequence of saturation we will also use in the
[seven-point argument](septic-all-heads.md). For a group \(G\) of
collinear quotient points and an outsider \(H\) off their line,
translate by one member of \(G\) and write the points on the line
as \(g_i u\), with \(u\) a primitive polynomial vector of degree
\(a\). Primitivity makes every \(g_i\) polynomial of degree at
most \(D-a\), and \(u\) never vanishes. The determinant with \(H\)
and two members of \(G\) equals, up to sign,
\[
               (g_i-g_j) B_H,\qquad B_H=\det(u,H).
\]
Both factors use their full degrees \(D-a,D+a\) on the grid.
Both are squarefree. Indeed a double root forces three equal
points, so both factors must vanish there, exceeding the allowed
order if either has a multiple root. At a root of \(B_H\) all
but at most one member of \(G\) equals \(H\). Two deviating members
would have to agree with each other by the determinant zero, and
the resulting double zero would require equality with \(H\) too.

In particular \(l=|G\cap A_j|\), when positive, is at least
\(|G|-1\) for a maximal line. If the block includes an outsider
use the preceding observation. Otherwise its complement contains an
outsider and cannot contain two members of \(G\), by (3).

Suppose five points are collinear. Their counts \(q_i\) equal a
common \(q\), by comparing triples using the sixth point.
Then \(a=16+2D+3q\) in (4), so \(q\ge D+3\). Counting pairs
gives
\[
       10D\ge\sum_j\binom l2\ge15q/2,
\]
impossible for \(D\le7\).

Consequently all six counts equal a common \(q\). To compare
two indices choose a pair among the other four that makes a
basis with either. If those four are collinear, both indices
are outside their line. Otherwise take a triangle among the
four. Each of the two indices can lie on at most one of its
three sides. It follows that
\[
  3q=16-b+2D,\qquad a=32+4D-b,\qquad D+b\le7,\quad q\ge D+3.
\]
Indeed (4) gives \(D+b\le9\), and the first identity makes
\(D+b\) congruent to one modulo three.

We record the following slightly stronger exclusion. Four distinct
collinear words cannot have \(4(D+3)\) or more memberships in
blocks of three or four equal values, one block per quotient site.
If \(n_3,n_4\) count such blocks, then
\[
       4(D+3)\le 3n_3+4n_4,\qquad 3n_3+6n_4\le6D .
\]
The only tuples \((D,n_3,n_4)\) are
\((6,12,0),(7,12,1),(7,14,0)\).
In the last case all pairs meet seven times. Thus any two omission
counts add to seven, impossible for four integers. In the first
two cases remove the common quotient root of the four differences
if present. Project to one scalar coordinate by a linear functional
preserving distinctness. There are just six nonzero differences
to preserve. In both cases the twelve triples use the full budget
of 36 equalities for the six pairs of sextics, so projection cannot
create another coincidence.

The result is four distinct sextics of degree at most six, with
twelve triple sites and exactly three omissions per word.
Subtract word zero. With \(L_i\) the monic locator of the three
sites omitting word \(i\), the other words have the form
\(c_i L_j L_k\) for \(\{i,j,k\}=\{1,2,3\}\) and nonzero constants
\(c_i\). At the three sites omitting zero the three values
\(c_i/L_i\) agree. Thus the differences \(L_i/c_i-L_j/c_j\)
are multiples of \(L_0\), giving four disjoint full cubic
fibers of one pencil. The verifier excludes this on the actual
second field. Fix the first fiber through one by rotation.
Of 30,030 ordered pairs of disjoint triples, 29,958 give no
third full fiber and 72 give just one. None gives two. This excludes a four-point
line here, since its memberships sum to \(4q\ge4(D+3)\).

## The final two units

There is no group of four collinear points. Every nonblank block
\(A_j\) has size at least three. Otherwise a basis in its complement
would contradict (3). If the size is three, the complementary
three points must be collinear. Extend a pair of those points to
a basis using one point from \(A_j\). The basis has multiplicity
one by (3), so its raw determinant is nonzero at this fiber.
In particular the six values there are not all collinear.

Budget three raw matches even at blanks, and \(|A_j|\) elsewhere.
This costs \(s(a+2b)\). Each common root adds at most three.
At a nonroot with a rank-one matrix the gain is at most two.
Indeed when the budget is three, some raw triangle is noncollinear,
so a rank-one transformation cannot identify all six. The same
holds on a blank since every basis has multiplicity one there.
Rank zero is impossible for a nonscalar matrix on the grid. It
would make all entries multiples of one combination of \(U,V\).
Thus the singular sites outside the roots add at most \(4g\) in
the nonscalar case, and nothing in the scalar case. Since
\(3m+3-4g\ge2\) under our hypotheses, the respective bounds
on \(\deg J\) give
\[
  \sum_i c_i\le s(a+2b)+3(8-D)s-2
    =s(56+D+b)-2\le63s-2.
\]
This contradicts the required sum. The two-unit margin uses the degree bound and the
cubic test on the second field.

At positive width, project the component rows by a single linear
functional. Take exactly \(63s/2+1\) witnesses if needed.
For each selected witness the second row has a failed
interpolation check on \(k+1\) sites. Preserve its nonzero discrepancy
vector under the projection. There are at most \(2n+1<p\) vectors
to preserve. The projected scalar witnesses still certify badness
on the same sets. The upper proof applies, and the lower witness
can be repeated in each row.

## Reproduction

This is a written proof. The arithmetic and finite cubic test use
Python 3.12. The optional second command checks the integer cases
with Z3.

~~~sh
python3 -B scripts/probes/probe_septic_six.py
python3 -B scripts/probes/probe_septic_six.py --smt
~~~
