# Optimality among rational transforms of the six septics

At the second named prime and half rate, consider the six pairs
\(p_i=(U_i,V_i)\) of [the 369,098,752-error construction](septic-half-mca.md).
For \(n=16s=2^{30}\) and \(k=8s\), take **any** substitution
\(R(X)=\phi(X^m)\) with \(m\ge1\) and \(\phi\) fractional linear.
Allow arbitrary rational functions as entries of a vector \(A(X)\)
and a two by two matrix \(B(X)\). Require only that the six outputs
\[
                  h_i(X)= A(X)+B(X)p_i(R(X))
\]
are polynomial pairs of degree below \(k\). The matrix can be
singular. Cancellations at poles are allowed. The receiver is arbitrary.

Among bad scalars whose witnesses are folds of these pairs, the
earliest possible overflow of the \(2n\) budget is **369,098,752
errors** on every coset. This includes witnesses with several fresh
hits per label. The upper construction uses the identity \(\phi\)
on a normalized subgroup. It also works on cosets by scaling.

For a general nonconstant rational substitution to permit an earlier
overflow, it must have degree between **52,195,784 and 67,108,863**,
and at least 52,195,784 grid sites must map to one sixteenth root.
This result concerns the six specified pairs. Other polynomial
families and additional witnesses remain open.

## Six large agreement sets are necessary

Suppose the preceding error count \(e=11s/2-1\) permits more than
\(2n\) distinct labels. Choose one of the six witness pairs for each.
Write \(c_i\) for the number of sites where the received pair equals
\(h_i\). The fold needs at least \(\max(1,n-e-c_i)\) fresh hits off
that set, since otherwise its entire witness is joint. Different
labels assigned to one pair use disjoint fresh sites. Consequently
each pair gives at most \(e+1\) labels. All six pairs must be distinct.

If one pair has \(c_i<n-e-1\), it gives at most
\(1+\lfloor e/2\rfloor\) labels. This and five times \(e+1\)
fall below budget. Therefore the sum \(I=\sum_i c_i\) is at least
\(63s\). Write \(l_x\) for the number of these six matches at \(x\).

If the pairs are collinear over the rational function field, every
triangle determinant is identically zero. The values are collinear at
each site. At a site with a match, all nonzero discrepancies are
proportional and can give at most one fresh label in total. An
uncovered site gives at most six. Thus the number \(u\) of uncovered
sites exceeds \(n/5\). Counting pairs on the covered sites gives
\[
  4I-10(n-u)\le\sum_x\binom{l_x}2\le15(k-1).
\]
The first inequality uses \(\binom l2\ge4l-10\) for every integer
\(l\). For the second, two distinct pairs can coincide at no more
than \(k-1\) sites. At \(I\ge63s\) these inequalities contradict
\(u>n/5\).

## Removing the common factor of the triangle determinants

Consider the noncollinear case. For every three-element set
\(T=\{a,b,c\}\) in increasing order form
\[
          D_T(Y)=[p_b(Y)-p_a(Y),p_c(Y)-p_a(Y)],
\]
where the brackets denote the determinant. The monic gcd of the
twenty polynomials is
\[
 H(Y)=(Y-z^3)(Y-z^{11})(Y-z^{10})^2(Y-z^{12})^2.
\]
The largest degree is 14. Homogenize \(D_T/H\) to degree eight,
giving \(M_T\). These forms have no common projective zero. All
finite calculations here are made at the actual second prime and
checked for all eight choices of the primitive sixteenth root \(z\).

Write \(R=P/Q\) in lowest terms of degree \(d\). For the six outputs,
the corresponding triangle determinants are
\[
                   Z(X)M_T(P(X),Q(X))
\]
with a common nonzero rational function \(Z=\det(B) H(R)/Q^8\).
The \(M_T(P,Q)\) have no common finite zero, so \(Z\) is a polynomial.
One has degree \(8d\), by evaluating the forms on the nonzero pair
of leading coefficients of \(P,Q\) at degree \(d\). The output
degree constraint gives
\[
                   \deg Z+8d\le 16s-2 .                 \tag{1}
\]

At a site of order zero of \(Z\), any triangle with two matching
indices must have \(M_T(R)=0\), in homogeneous notation. At a site
of order one, every triangle of three matching indices must have
\(M_T(R)=0\), since the two differences give a double zero.
Let \(r_0,r_1\) be upper bounds on the resulting match counts.

| Argument \(R(x)\) | \(r_0\) | \(r_1\) |
|---|---:|---:|
| \(z^j\) for \(j=0,6\) | 4 | 5 |
| \(z^j\) for \(j=3,11\) | 2 | 5 |
| \(z^j\) for \(j=10,12\) | 1 | 3 |
| Other sixteenth roots | 3 | 4 |
| All other values including infinity | 1 | 3 |

To verify the table, take every subset of the six indices. For
column zero take the gcd of all normalized minors meeting the subset
at least twice. For column one take the gcd over triples in the subset.
Only sizes at least two and four respectively need testing.
The verifier divides out all factors belonging to sixteenth roots
and checks that each remaining gcd is constant. In each test at
least one polynomial has degree eight, excluding infinity.

## Two prices and a degree restriction

For \(w=3,5\), let \(b_w(y)=\max(2r_0,2r_1-w,12-2w)\) at argument
\(y\). At any site,
\[
                   2l_x\le b_w(R(x))+w\,\mathrm{ord}_x Z .
\]
The ordinary values of \(b_3,b_5\) are 6 and 2. The sums of their
excesses at the sixteen special values are 6 and 58, respectively.
Let \(f\) be the largest number of grid preimages of any one
sixteenth root, so \(f\le d\). Summation and (1) give
\[
\begin{aligned}
  126s&\le2I\le6n+6f+3(16s-2-8d),\\
  126s&\le2I\le2n+58f+5(16s-2-8d).
\end{aligned}
\]
The first forces \(d<s\). The second forces \(18f\ge14s+10\).
In particular \(f>s/2\). For \(R(X)=\phi(X^m)\) each fiber on
a coset is empty or has \(\gcd(m,n)\) points. Since \(m=d<s\)
and \(n\) is dyadic, this is at most \(s/2\), a contradiction.
The same interval excludes every substitution of degree divisible
by \(s/4\).

## Reproduction

The [integer and polynomial checks](../../../scripts/probes/probe_septic_substitutions.py)
use Python 3.12. An optional independent Z3 check rules out the
listed integer cases and verifies that the unrestricted relaxation
is still feasible. A feasible relaxation alone supplies no rational map.

~~~sh
python3 -B scripts/probes/probe_septic_substitutions.py
python3 -B scripts/probes/probe_septic_substitutions.py --smt
~~~
