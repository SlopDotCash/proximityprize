# A differential obstruction for a single split triple

Let \(n>12\) and \(n/5<m\le4n/15\). Work over an algebraically
closed field in characteristic zero or \(p>400n\). Let \(A,B\)
be coprime degree-\(m\) polynomials for which \(A,B,A-B\) each
have \(m\) distinct roots in \(\mu_n\), and suppose
\(m\nmid n\). Write \(\theta=X\,d/dX\). For **every** nonzero
polynomial \(S\) and polynomial matrix \(M\) of degrees at most
\(q\) satisfying
\[
             S\theta\binom A B=M\binom A B,
\]
one has
\[
                          8q\ge5m-n.                  \tag{1}
\]
In particular, predicting the velocities \(xA'(x)/B(x)\) on the
zeros of \(A\) and \(xB'(x)/A(x)\) on the zeros of \(B\) by
two rational functions with a common denominator and numerators of
degree at most \(l\), with the denominator also of degree at most
\(l\), requires \(8(l+e)\ge5m-n\), where \(e\) counts the
total exceptions. Indeed the matrix construction in the
[moving-quartic proof](half-quartet-velocities.md) gives \(q=l+e\).
Any two of the three complete fibers can be chosen by a constant
change of coordinates.

At the [first-prime quarter successor](quarter-successor-split-pencil.md),
**447,392,428 errors**, this requires \(l+e\ge33554431\).
The two adjacent odd degrees \(2^{28}-1,2^{28}+1\) require
**33554432** and **33554433** respectively, even without a paired
pencil. The proof concerns a single map with no condition on a
second partition or on its monodromy. It leaves existence open.

## Recovering the holes as a fourth factor

Assume \(8q<5m-n\). Put \(k=n-4m\),
\(F=UV(U-V)\), and \(H=(X^n-1)/F(A,B)\), a polynomial
of degree \(m+k\). On binary forms take the derivation
\[
      \nabla=\theta+(S^{-1}M(U,V)^t)\cdot(\partial_U,\partial_V),
      \qquad D=S\nabla.
\]
Evaluation at \((A,B)\) intertwines \(\nabla\) with \(\theta\).
Write \(F_i=S^i\nabla^i F\) for \(i=0,1,2\). Their coefficients
are polynomials of degrees at most \(iq\) since
\(F_2=DF_1-(\theta S)F_1\).
Now form the binary cubic
\[
     C=S^2(\nabla^2-n\nabla)(HF)
      =h_0F_2+h_1F_1+h_2F_0,
\]
where
\[
 h_0=H,\qquad h_1=S(2\theta-n)H,\qquad
 h_2=S^2(\theta^2-n\theta)H.
\]
It evaluates to zero, with coefficient degrees at most \(m+k+2q\).

The forms \(F_0,F_1\) are coprime over the function field.
Indeed if one of \(U,V,U-V\), say \(L\), divides \(F_1\),
then \(L\mid DL\) by the product rule and squarefreeness.
Proportionality uses a polynomial scalar since \(L\) has constant
coefficients. Evaluating gives \(L(A,B)\mid S\theta L(A,B)\),
so the \(m\) simple nonzero roots force \(\deg S\ge m\), impossible.

If \(C=0\) we already have the vector equation
\((\nabla^2-n\nabla)(HF)=0\) with a fixed squarefree cubic.
Otherwise
\[
                    C=(BU-AV)G
\]
for a nonzero binary quadratic \(G\) of coefficient degree at most
\(k+2q\). Indeed the linear factor is primitive by coprimality,
and degrees in \(X\) add in the polynomial ring in three variables.

Let \(W\) be the span of \(F_0,F_1,F_2\) over the function field.
Its annihilator is spanned by polynomial rows of degree at most
\(3q\), by solving for pivot coordinates using minors of a maximal
independent subset. For each such row \(\lambda\),
\[
              B\lambda(UG)=A\lambda(VG).
\]
Both contractions have degree at most \(k+5q<m\), so both vanish.
Thus \(UG,VG\) belong to \(W\). Dimension two would make all
members multiples of \(G\), contradicting coprimality. Hence the
three forms are independent.

Choose a nonzero three-row minor \(D_0\) of the coefficient matrix
of these three columns, of degree at most \(3q\). Solving for
\(UG,VG\) by Cramer's rule gives linear forms \(L_i\) with
denominator \(D_0\) satisfying
\[
    L_i(A,B)=h_i,\qquad
    \deg_X(D_0 L_i)\le k+(3+i)q .
\]
More explicitly, if the solutions for \(UG,VG\) have entries
\(u_i,v_i\) in this column order, take \(L_i=Vu_i-Uv_i\).
Evaluating the linear multipliers gives the coefficients of
\(B(UG)-A(VG)=C\), hence the claimed values by independence.
As forms, however, their combination equals
\(V(UG)-U(VG)=0\), giving
\[
                         L_0 F_2+L_1 F_1+L_2 F_0=0.       \tag{2}
\]
The degree bound follows by replacing the column of degree
\((2-i)q\) with one of degree at most \(k+2q\).

The differential relations defining the \(h_i\) lift without
an extra loss in \(m\):
\[
       2DL_0=L_1+nS L_0,\qquad
       2DL_1=4L_2+(2\theta S+nS)L_1+n^2 S^2 L_0.          \tag{3}
\]
In fact each identity holds after evaluation, by the product rule.
After multiplication by \(D_0^2\), the linear forms giving the
two differences have coefficient degrees at most \(k+7q\) and
\(k+8q\). Both are less than \(m\), so coprimality of \(A,B\)
forces the identities. Consequently \(L_1=S(2\nabla-n)L_0\)
and \(L_2=S^2(\nabla^2-n\nabla)L_0\). By (2) the quartic
\(P=L_0 F\) satisfies
\[
                     (\nabla^2-n\nabla)P=0 .             \tag{4}
\]

## Three fixed roots suffice

For clarity, in the cubic case set \(P=HF\), also satisfying (4).
Write \(Z\) for a formal parallel matrix around a generic nonzero
point \(x_0\), initialized to the identity and satisfying
\(\theta Z=(M/S)Z\) modulo \(T^h\), \(T=X-x_0\), \(h=350n\).
Avoid all poles and degeneracies of the forms in question. As in the
[moving basis argument](half-quartet-velocities.md#moving-basis-and-cross-ratio),
\[
           P(X;Z(U,V)^t)=Q_0+X^n Q_1 \pmod{T^{h+1}}        \tag{5}
\]
for constant forms. This construction uses division only by nonzero
field elements and integers through \(h\).

A repeated fourth root is impossible. It would give a fixed double
factor \(L\) among the three factors of \(F\); evaluating (4)
at its projective zero forces \((\nabla L)^2=0\) there since the
other two linear factors do not vanish. This contradicts
\(F_0,F_1\) coprime. Hence \(P\) is squarefree over
the function field. Three of its roots are constant because it is a
multiple of \(F\). **We do not require its possible fourth root
to be constant.**

## Recovering velocities from an ordered triple

Write \(d\in\{3,4\}\) for the degree of \(P\). Before computing
(5), make a constant coordinate change so its special fiber at
\(x_0\) has only finite roots. Denote its three fixed roots by
\(r_1,r_2,r_3\). The
connection matrix is conjugated by the same constant change.
Its projective velocity at a fixed finite root \(r\) is
\[
       v(r)=\frac{M_{11}r+M_{12}-r(M_{21}r+M_{22})}{S}.
\]
We show that each of these three functions is constant.

Write \(t=X^n\) and \(Q(t,Y)=Q_0(Y,1)+tQ_1(Y,1)\).
Its leading coefficient is nonzero and its roots distinct at
\(t=x_0^n\), by (5). There are \(d\) distinct formal roots
nearby, lifting by the simple-root recursion. Label three by
\(y_i(x_0)=r_i\). If \(z\) denotes the fractional linear action
of \(Z\), then \(z(y_i)=r_i\) modulo \(T^{h+1}\), since the root
through \(r_i\) of \(P\) is constant and simple.
Differentiating gives, modulo \(T^h\),
\[
          v(r_i)=z'(y_i)\,\frac{ntQ_1(y_i,1)}{Q_Y(t,y_i)} .       \tag{6}
\]
Here \(z'\) differentiates in the argument. The term differentiating
the matrix itself is exactly the velocity of its output because
\(\theta Z=(M/S)Z\).

Over the splitting field of \(Q(t,Y)\) take **every ordered triple**
of distinct roots, and use the unique projectivity sending the triple
to \((r_1,r_2,r_3)\) on the right of (6). For each fixed index
\(i\) this gives at most \(d(d-1)(d-2)\le24\) candidate values.
To verify degree control without any analytic continuation, write
that projectivity as \((aY+b)/(cY+d')\) using signed maximal minors
of the three rows
\((y_j,1,-r_j y_j,-r_j)\). These minors have total root degree at
most three. Their matrix is invertible since the triples consist of
distinct finite points. For each triple take the factor
\[
  (cy_i+d')^2 Q_Y(t,y_i) Z_* -
      (ad'-bc) nt Q_1(y_i,1).
\]
Its coefficient of \(Z_*\) is nonzero. Its degree in the roots
is at most eleven and its explicit degree in \(t\) at most one.
The product is symmetric in all roots, of total root degree at
most 264. Expressing it in elementary symmetric functions and
multiplying by the leading coefficient of \(Q\) to power 264
gives a nonzero polynomial \(B(t,Z_*)\) of degrees at most
\((288,24)\). Indeed elementary symmetric functions have ratios of
linear polynomials with this common denominator, and weighted degree
in the elementary symmetric functions is at most 264.

By (6), \(B(X^n,v(r_i))\) vanishes modulo \(T^h\). Clearing
\(S^{24}\) gives a polynomial of degree at most \(288n+24q<h\),
hence zero identically. Since \(24q<n\), grouping powers of
\(X^n\) shows that every coefficient of \(B\) as a polynomial
in \(t\) vanishes at \(v(r_i)\). At least one is nonzero, so
the rational function \(v(r_i)\) is constant.

The three distinct values of \(r_i\) determine the projective
quadratic vector field. Thus \(A/B\), in the corresponding chart,
satisfies \(\theta R=f(R)\) for a constant projective vector field.
It cannot be zero by separability. If it has a double zero, a
constant projective change reduces the equation to \(\theta R=1\),
impossible by the constant Laurent coefficient at zero. If it has
two distinct zeros the equation becomes \(\theta R=cR\). Every
zero or pole away from zero and infinity would give a pole of
\(\theta R/R\), since its order has absolute value at most
\(m<p\). Consequently the map is projectively equivalent to
\(X^m\). A full simple fiber on \(\mu_n\) forces \(m\mid n\)
by taking ratios of the preimages. This final contradiction proves
(1).

The [finite probe](../../../scripts/probes/probe_quarter_static_velocities.py)
checks the thresholds and ordered-triple derivative expressions.
[The Lean calculation](../../../ArkLib/Research/ProximityGap/Frontier/BinaryFormLowDegree.lean)
establishes the low-degree independence and kernel steps for a coprime pair.
The connection, minors and ordered-root argument remain written.

There is a [full-rank example](velocity-rank-barrier.md) on the
same field and domain with degree $3n/16$. Merely having three
split fibers cannot force predictors below the floor.
