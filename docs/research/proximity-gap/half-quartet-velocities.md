# A differential obstruction to low-degree velocities in a half-rate quartet

At the [first-prime half-rate successor](first-prime-punctured-four-list.md),
**268,435,457 errors**, every four-head witness must have highly
nonconstant derivatives on its complete triangle fibers. For either
triangle pencil of degree \(m=2^{28}-1\), choose any two of the
three complete fibers. Move their targets to zero and infinity by a
constant projectivity and write the resulting pencil as \(A/B\).
The velocities are the field elements
\[
 v_A(x)=xA'(x)/B(x)\quad(A(x)=0),\qquad
 v_B(x)=xB'(x)/A(x)\quad(B(x)=0).
\]
Any two polynomials of degree at most \(l\) predicting these
velocities, with \(e\) errors **in total** on the two fibers, satisfy
\[
                l+e\ge 134217721.
\]
The floor improves to **134217723** in the missing-edge pattern
and **134217724** in the triple pattern. In particular at least
two of the three fibers individually need interpolation degree at
least the stated floor for a perfect fit. Changing the chart at a
target only rescales its velocity by a nonzero constant. The result
also holds for rational predictors with a common denominator, as
specified below. It does not settle the existence of a quartet.

The mechanism is to differentiate a known grid identity twice in
the space of binary quartics. A low-degree connection would promote
a scalar equation to a vector equation. In a moving basis its
solutions are pencils in \(X^n\), which would force the cross ratio
of the four roots to have constant moduli. The proof uses truncated
differentiation in the stated characteristic, without a lifting
assumption.

## A general moving quartic

Work over an algebraically closed field of characteristic zero or
\(p>6n+12\). Put \(\theta=X\,d/dX\), \(n>12\). Let \(A,B\)
be coprime of degree \(m\) and let \(C(X;U,V)\) be a binary
quartic with polynomial coefficients of degree at most \(L\).
Suppose
\[
       C(X;A,B)=J(X)(X^n-1),\qquad 0\ne J,\quad \deg J=j .
\]
Assume the generic quartic has four distinct roots, with a cross
ratio \(R\) that is nonconstant of degree at most two in \(X\).
Suppose some polynomial matrix \(M\) and nonzero polynomial \(S\),
all entries of degrees at most \(q\), satisfy
\[
        S\theta\binom A B=M\binom A B.
\]
Then
\[
                         m\le L+2j+2q.                 \tag{1}
\]

To see the passage from velocities, suppose the roots of \(A,B\)
are simple and nonzero. If \(S v_A=b\) and \(S v_B=c\) on
their respective roots for \(S,b,c\) of degrees at most \(q\),
then take off-diagonal entries \(b,c\). The diagonal entries are
\((S\theta A-bB)/A\) and \((S\theta B-cA)/B\), polynomials of
degree at most \(q\). A common rational denominator and numerators
of degrees at most \(l\) with \(e\) exceptions give \(q=l+e\)
by multiplying all three polynomials by the locator of the exceptions.
Poles at tested sites can always be counted as exceptions.

## Differentiation and the degree test

On binary forms over the function field take the derivation
\[
    \nabla=\theta+\left(S^{-1}M\binom U V\right)_1\partial_U+
                       \left(S^{-1}M\binom U V\right)_2\partial_V .
\]
By the chain rule, evaluation at \((A,B)\) intertwines \(\nabla\)
with \(\theta\). Thus with \(P=C/J\) the binary form
\((\nabla^2-n\nabla)P\) evaluates to zero. Clearing the denominator
\(J^3 S^2\) gives a polynomial binary quartic of coefficient degree
at most \(L+2j+2q\). Indeed \(\nabla P\) has denominator
\(J^2 S\) and numerator degree at most \(L+j+q\). The next step
adds at most \(j+q\), using the logarithmic derivative of the
denominator. If the bound were below \(m\), this quartic would be
zero identically. In a homogeneous relation
\(\sum_{i=0}^4 c_i A^i B^{4-i}=0\), reduction modulo \(A\)
first forces \(A\mid c_0\). The degree bound kills that coefficient.
Divide by \(A\) and repeat.

## Moving basis and cross ratio

Assume therefore \((\nabla^2-n\nabla)P=0\) as a form. Choose a
nonzero point \(x_0\) with \(JS\ne0\) and four distinct quartic
roots, and put \(T=X-x_0\), \(h=6n+12\). Solve for a matrix
\(Z\) with \(Z(0)=I\) and \(\theta Z=(M/S)Z\) modulo \(T^h\).
This determines all coefficients through degree \(h\), since at
step \(i=1,\ldots,h\) the divisor is \(ix_0\). In particular
\(Z\) is invertible in the truncated local ring. For
\(Q=P(X;Z(U,V)^t)\), meaning substitution of the two entries of
the transformed column, the chain rule twice gives
\[
            (\theta^2-n\theta)Q=0\pmod{T^{h-1}} .
\]
Thus \(Q=Q_0+X^n Q_1\pmod{T^{h+1}}\) for constant binary quartics
\(Q_0,Q_1\). Indeed the two scalar solutions \(1,X^n\) have
independent initial jets and subsequent coefficients through degree
\(h\) are uniquely determined by division by \(i(i-1)x_0^2\).

For a binary quartic \(aU^4+bU^3V+cU^2V^2+dUV^3+eV^4\) take
\(I=12ae-3bd+c^2\) and the ordinary binary discriminant \(\Delta\).
The ratio \(I^3/\Delta\) is unchanged by invertible substitutions
and scalar rescaling. For example under a diagonal substitution or
coordinate swap this follows immediately, and under \(U\mapsto U+tV\)
by expanding \(I\) and taking the product of squared brackets of
the four linear factors for \(\Delta\). These transformations
generate the invertible matrices over a local ring by elimination.
On \(UV(U-V)(U-RV)\) this ratio is
\[
                 j_*(R)=\frac{(1-R+R^2)^3}{R^2(1-R)^2}.
\]
Consequently \(j_*(R(X))\) agrees modulo \(T^{h+1}\) with
\(I(Q_0+X^n Q_1)^3/\Delta(Q_0+X^n Q_1)\). Both denominators
are units there. The first rational function has degree at most 12
and the second is a quotient of polynomials of degree at most \(6n\)
in \(X\). Cross multiplication gives equality identically. But a
nonconstant rational function in \(X^n\) has degree at least \(n\),
whereas \(j_*\circ R\) has degree 6 or 12. This proves (1).

## The actual markings

Use the [paired-pencil table](half-quartet-exceptional-ratios.md#pencils-and-notation)
with \(F=A/B\), \(R=F/G=N_R/D_R\) in reduced form, and
\([a]=X-a\). First take
\[
     C_* = UV(U-V)(D_R U-N_R V).
\]
Its evaluation at \((A,B)\) is a nonzero scalar times
\((X^n-1)D_R\prod_i M_i/Q_*\), where \(Q_*\) is the simple
locator of all marked sites. Cancel in
\(Q_* /(D_R\prod_i M_i)=K/J\). Up to scalars the resulting
denominators are \([b][d][f]\), \([b][d]\), \([d]\) in the
three cases. Indeed \(D_R\prod_i M_i\) is the square of that
denominator, and \(Q_*\) contains each displayed factor once.
Use \(C=K C_*\), absorbing the constant in \(J\).

| Pattern | Marks | \(\deg K\) | \(\deg R\) | \(L\) | \(j\) | Minimum \(q\) |
|---|---:|---:|---:|---:|---:|---:|
| Complete | 8 | 5 | 2 | 7 | 3 | 134217721 |
| Missing edge | 6 | 4 | 2 | 6 | 2 | 134217723 |
| Triple | 5 | 4 | 1 | 5 | 1 | 134217724 |

The quartic has roots \(0,\infty,1,R\). A constant change of
the two numerator and denominator coordinates simply makes the
inverse substitution in the quartic and preserves the degree bounds.
For the other pencil one must also account for the moving change
of coordinates, as detailed below.

In the complete and missing-edge patterns take
\(A'=[a]A/[b]\), \(B'=\kappa[c]B/[d]\) for \(G\).
The last two factors \(A'-B'\) and \(A'-R^{-1}B'\) equal
\([a] (A-RB)/[b]\) and \([a] (A-B)/[b]\), respectively.
Thus the same table applies with \([a],[c]\) replacing
\([b],[d]\) in the denominator and the private classes 2 and 3
exchanged. In the triple case take \(A'=A\) and
\(B'=\kappa[c]B/[d]\), so the last two factors are \(A-RB\)
and \(A-B\), respectively. The denominator is then \([c]\).
These pairs are reduced by the private-site table. All three
complete fibers of either map have degree \(m\) with distinct
finite nonzero roots. This verifies the hypotheses for all choices.

## A separate support consequence

Even before differentiation, the four-root form \(C_*\) itself
gives a useful frequency count. Its evaluation is a nonzero scalar
times \(J(X)(X^n-1)/K(X)\), with coprime \(J,K\). It is nonzero
on precisely the roots of \(K\) in the grid, namely five, four or
four sites. By the [dyadic uncertainty bound](half-successor-sparse-heads.md)
at least \(n/4\) of its cyclic coefficients are nonzero. If the two
rows jointly use \(s\) exponents, their fourfold sumset has size at
most \(\binom{s+3}{4}\), and the coefficients of \(C_*\) introduce
at most \(1+\deg R\) shifts. Thus each triangle pencil in the
pair requires at least **214 distinct degrees**, or **237** in the
triple case. The joint support is invariant under invertible constant
row operations. These bounds concern the reduced triangle pairs
themselves, as opposed to the original heads or the four full
error locators.

The [finite probe](../../../scripts/probes/probe_half_quartet_velocities.py)
checks the three degree floors and six small paired-pencil examples.
Lean checks [the bounded-degree kernel](../../../ArkLib/Research/ProximityGap/Frontier/BinaryFormLowDegree.lean).
The differential argument is written. See the
[arithmetic assessment](december-arithmetic-transfer.md) for the
motivation from the December abc manuscript.
