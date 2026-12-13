# Separating repeated factors in the derivative coefficient

Let \(n=2^{30}\). In characteristic zero or prime characteristic
above \(2^{157}\), every received word on every injective grid of
this size has lists of size at most \(n\) through the indicated
error counts, at every positive interleaving width. This strengthens
the [symmetric contact matrix bounds](symmetric-all.md) on both
named fields. It leaves the exact first failures open.

| Rate | Safe through | First failure at least | Additional safe errors |
|---|---:|---:|---:|
| \(1/2\) | 323,411,037 | 323,411,038 | 214,748 |
| \(1/4\) | 555,017,148 | 555,017,149 | 214,748 |
| \(1/8\) | 713,716,190 | 713,716,191 | 1,503,239 |
| \(1/16\) | 822,217,801 | 822,217,802 | 268,435 |

The new step at the two lower rates concerns a repeated factor
of the coefficient of the squared derivative. If it also divides
the linear coefficient, one can divide the separant on every
solution. Otherwise a local derivative identity saves additional
intersection length in the vertical direction. The argument
is written. The [verifier](../../../scripts/probes/probe_split_contact_weights.py)
checks the finite inequalities, reusing the local mark enumeration
and the linear comparisons from the previous verifier. The
[second verifier](../../../scripts/probes/probe_split_contact_intervals.py)
checks 252 local coefficient relations by row reduction and
reconstructs the interval comparisons. Its optional `--smt` flag
also checks the real intervals with Z3.

## Set-up and parameters

Use the scalarization, first-order interpolation and group assignment
of the preceding proof. In that notation, \(d=nR-1\) bounds the
message degree, \(t=\lceil sn\rceil\) is the number of required
hits, \(r_0\) and \(h_0\) are the primary order and derivative cap,
and \(L=\lfloor n/\ell\rfloor\) is the threshold for a large factor.
All four rows use \(h_0\le6\).

| Rate \(R\) | \(s\) | \(r_0\) | \(h_0\) | \(b_0\) | \(\ell\) | \(b_{\rm cut}\) |
|---|---:|---:|---:|---:|---:|---:|
| \(1/2\) | 0.69880 | 21 | 5 | 29 | 400 | 11 |
| \(1/4\) | 0.48310 | 15 | 6 | 28 | 400 | 10 |
| \(1/8\) | 0.33530 | 13 | 5 | 34 | 256 | 11 |
| \(1/16\) | 0.23425 | 10 | 5 | 37 | 128 | 12 |

Write \(g\) for the squarefree product of the large factors,
\(D<r_0t\) for its weight under weights \(1,d,d-1\) on \(X,Y,V\),
and \(v=\deg_V g\). The primary surpluses in rate order are
367,224,036, 1,195,080,229, 252,871,266 and 1,693,833,991. The
total \((Y,V)\)-degree bound is \(b_0=\lfloor(r_0t-1)/(d-1)\rfloor\).
There must be a large factor in a list exceeding \(n\), since
\(h_0L+b_0\le n\). The individual hit costs of the preceding
proof exclude \(3\le v\le h_0\) and exclude \(v=2\) at weights
\(D\ge b_{\rm cut}d-2\). The same parabolic source and mixed
resultant comparisons are checked on 14, 15, 10 and 8 intervals,
respectively. All subsequent quadratic bands are
\(bd-2\le D\le (b+1)d-3\) with \(2\le b<b_{\rm cut}\).

## A cancellation at the received ordinate

Write the derivative quadratic as \(g=A+B V+T V^2\). Use
\(u=X-x,\ S=Y-y\) at a received point. Let \(o\) be the order in
\(u\) under \(S=uz,\ V=z+u w\). For a plane polynomial, ordinary
order gives \(u,S\) weight one, and vertical order gives \(u,S\)
weights two and one. If \(T\) has ordinary order \(l\), both
\(A,B\) have ordinary order at least
\[
                  p=\max(0,o-2+\mathbf1_{l\ge o-1}).
\]
Indeed the coefficients in \(w\) give ordinary orders at least
\(o-2,o,o+2\), respectively, for
\[
        T,\qquad uB+2ST,\qquad u^2 A+uSB+S^2T .
\]
The block argument gives vertical order at least \(o\) for \(T\).

The polynomial
\[
                         B+S T_X                              \tag{1}
\]
has vertical order at least \(o\), and ordinary order at least \(p\).
Here \(T_X\) means differentiation at fixed \(Y\). Write subscripts
\(i,j\) for coefficients of \(u^iS^j\), with out-of-range subscripts
read as zero. No term of \(B\) can have vertical weight below
\(o-1\). Indeed ordinary order is at least \(o-2\), and the possible
coefficient \(B_{0,o-2}\) vanishes by the order of \(uB+2ST\)
together with \(T_{1,o-3}=0\). At weight \(o-1\) only two terms
of \(B\) are possible. The coefficients of \(uS^o\) in the third
expression and \(u^2 S^{o-3}\) in the second give
\[
       B_{0,o-1}=-T_{1,o-2},\qquad B_{1,o-3}=-2T_{2,o-4}.
\]
These cancel the weight-\((o-1)\) part of \(S T_X\). At the small
orders where a coefficient would have a negative index the
corresponding terms are absent. Finally \(S T_X\) has ordinary
order at least \(l\ge p\). This proves (1).

## Two charges for repeated factors

Factor \(T=C(X)\prod_i L_i^{m_i}\), with primitive pairwise coprime
squarefree pieces. We permit more than one piece with the same
multiplicity. Let \(a_i=\deg_Y L_i\) and \(a_i d+w_i\) be its
weight. At a site let \(l_i,l_i+v_i\) be its ordinary and vertical
orders. As in the preceding proof, \(0\le v_i\le l_i\) and
\(l_i+v_i\le a_i\).

Suppose \(P=L_i\) occurs with multiplicity at least two and is
coprime to \(B\). Then \(P\mid T_X\). The restriction of (1) to
\(P=0\) equals that of \(B\). The new inequality is
\[
     \sum_x [l_i p+v_i(o-p)]
       \le a_i(D-d+1)+(b-1)w_i .                            \tag{2}
\]
To see the lower contribution, let the actual ordinary order of
(1) be \(p+\delta\). Its strict transform at the vertical direction
has order at least \((o-p-\delta)_+\), by writing \(u=S u'\) and
dividing by \(S^{p+\delta}\). The local intersection at the original
point includes at least
\[
 l_i(p+\delta)+v_i(o-p-\delta)_+\ge l_i p+v_i(o-p).
\]
If \(P\) does not meet the point, the desired lower charge is zero.
The resultant with \(B\), of weight at most \(D-d+1\) and ordinate
degree at most \(b-1\), bounds the total by the right side of (2).
Although (1) depends on the received ordinate, this resultant is
global because adding an element of the ideal \((P)\) preserves
each local intersection.

Now suppose instead \(P=L_i\) occurs at least twice in \(T\) and
divides \(B\). Put \(\Delta=B^2-4AT\). The polynomial
\(\Delta/P^2\) has weight at most \(2(D-d+1-a_i d-w_i)\).
The identity
\[
   \Delta=(B+2zT)^2-4T(A+zB+z^2T)
\]
under \(S=uz\) gives ordinary order at least \(2(o-1)\)
for \(\Delta\). On each retained section \(f\),
\[
     (\Delta/P^2)(X,f)=
       \left(\frac{g_V(X,f,f')}{P(X,f)}\right)^2\ne0.
\]
Here \(P(X,f)\ne0\) since the leading coefficient is nonzero on
the retained section. Also \(P\mid g_V\) as polynomials. Thus
every set \(S_f\) of \(t\) marked hits of \(f\) satisfies
\[
             \sum_{x\in S_f}(o-1-l_i)_+
                   \le D-d+1-a_i d-w_i .                   \tag{3}
\]
Both (2) and (3) apply even when the quadratic is reducible.

## Numerical coverage

Use the profile enumeration of the preceding proof. Its costs
apply unchanged to the refined pieces, since the proofs use
squarefreeness and pairwise coprimality. The ordinate degrees
of \(B,T\) are bounded by \(b-1,b-2\) even when the endpoint
inequalities are tight. The uniform comparisons may therefore use
11 for the upper cap multiplying \(w_i\) in the original intersection
cost and clip the content order at 13. The clipped order still
permits \(o\le13\). The uniform prices here are in millionths, with
a signed price only for the equality counting \(t\) marked hits.

Exactly five combinations require a split. In the table, \(a_1,a_2\)
are the degrees of the pieces of multiplicities one and two
before splitting, with zero denoting an absent piece.

| Rate | Band \(b\) | \(a_1\) | \(a_2\) |
|---|---:|---:|---:|
| \(1/8\) | 8 | 0 | 3 |
| \(1/8\) | 9 | 0 | 3 |
| \(1/8\) | 10 | 2 | 3 |
| \(1/8\) | 10 | 0 | 4 |
| \(1/16\) | 11 | 1 | 4 |

For each of these, take the gcd of the multiplicity-two piece with
\(B\) and its complementary factor. Try every ordinate degree of
the gcd from zero through \(a_2\), omitting constant pieces. The
shared piece supplies (3) and its complement supplies (2). Clip
the content order at \(b+2\) for these tests. Every local order
bound is preserved. The global resource simplex is
\[
 \deg C+\sum m_i w_i\le D-2(d-1)-d\sum m_i a_i .
\]
For a residue comparison on a given band, the weighted right sides
are affine in the resources. It suffices to allocate all slack to
one resource at a time. Any unused slack may first be added to the
content, which cannot reduce any upper allowance. On each vertex the
original mean-order lower bound is concave in \(D\), so the two
endpoints suffice.

Use uniform secondary order 50,000 except at quarter rate and
\(b=9\), where the order is 200,000 and the derivative cap is 89,360.
The mixed resultant comparison uses \(b\) for the total
\((Y,V)\)-degree of this derivative quadratic. It is indeed at most
\(b\) throughout the band. Of the 778 original rate, band and
profile combinations, the five splits give 795 cases in all.
Of these, 780 use ordinary mean comparisons, with minimum gap
at least \(0.000249\). The remaining 15 use individual penalties
and global site prices as in the preceding proof. The allowed
individual penalties now include (3). Its bound is nondecreasing
on every resource vertex as \(D\) increases, since the slope of
\(w_i\) there is zero or \(1/m_i\). Thus the same affine dependence
on resources and concavity of the tangent test in \(D\) apply.
The exact verifier checks the source surplus, mixed resultant and
coverage through both endpoints.

## Linear factors and final bounds

The single remaining large factor is linear in the derivative and
has at least \(M=n-(h_0-1)L-b_0\) sections in a proposed violation.
Use the normalized count below total degrees 2, 3, 5 and 7 respectively.
For higher degrees the [symmetric contact matrix argument](symmetric-all.md#two-ranks-of-the-same-data)
applies unchanged. The verifier repeats the linear coefficient and
site-order comparisons with the new parameters and checks the following
bounds.

| Rate | Excess | Rank at most | Nullity at least | Integral degree at most |
|---|---:|---:|---:|---:|
| \(1/2\) | 0.96 | 1,052,267,002 | 10,737,377 | 99 |
| \(1/4\) | 0.96 | 1,052,267,001 | 8,053,025 | 131 |
| \(1/8\) | 0.93 | 1,036,160,877 | 20,803,697 | 50 |
| \(1/16\) | 0.85 | 993,211,205 | 46,976,150 | 22 |

The bounds on split targets with a moving branch value are 34,655,
44,283, 20,505 and 9,817, respectively. Each is less than the
required nullity plus one. The stationary case fails the same
Riccati comparison. These deductions use the
[written first-integral argument](quarter-list-darboux-cofactors.md#from-cofactor-relations-to-completely-split-fibers).
The [Lean rank theorem](../../../ArkLib/Research/ProximityGap/Frontier/SymmetricContact.lean)
addresses the dimension step given its algebraic inputs. The local
profile bounds, factorization and geometric deduction here remain
external to Lean.

~~~sh
python3 -B scripts/probes/probe_split_contact_weights.py
python3 -B scripts/probes/probe_split_contact_intervals.py
python3 -B scripts/probes/probe_split_contact_intervals.py --smt
~~~
