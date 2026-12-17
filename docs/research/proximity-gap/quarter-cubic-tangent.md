# Tangent lines improve the common ramification threshold

Work over an algebraically closed field of characteristic zero or
\(p>3m\). Let \(S\) be any \(3m\) distinct finite sites and
assume \(3\nmid m\). Suppose two degree-\(m\) maps give
**distinct unordered partitions** of \(S\) into three complete
simple fibers. For their homogeneous ramification forms \(W_1,W_2\),
put
\[
         g=2m-2-\deg\gcd(W_1,W_2).
\]
Then
\[
                            7g\ge5m+4.                       \tag{1}
\]
This strengthens the threshold from interpolation at one pair of
labels. At the [first-prime quarter-rate successor](quarter-successor-split-pencil.md)
\(m=268435454\), it requires at least **191739611** units of
ramification on each side after cancellation. Prescribing **345131296** common critical sites or units of
ramification alone therefore forces uniqueness. This
is a statement about a fixed unlabelled union. It does not decide
whether a single partition occurs.

## A curve on the Fermat cubic

Normalize both triples of targets to the cube roots of unity.
Write the maps \(U_i/V_i\) in coprime degree-\(m\) binary forms,
scaled so that \(U_i^3-V_i^3=L_S\), the homogeneous locator.
Thus
\[
     X=(U_1,V_1,U_2,V_2):\mathbf P^1\to\mathbf P^3
\]
has degree \(m\) and lies on the smooth cubic surface
\(F=X_0^3-X_1^3-X_2^3+X_3^3=0\). Write \(F(A,B,C)\)
for the symmetric trilinear polarization with diagonal \(F\).

If the image lies in a plane, it is a curve of degree at most
three dividing \(m\). The plane is not contained in the cubic
by smoothness. A line would make the two rational maps projectively
equivalent, giving the same partition. In the conic case the
parametrization factors through a degree-\(m/2\) map to the smooth
conic. The common ramification of all coordinates then has degree
\(m-2\) by Riemann–Hurwitz, since the conic is embedded.
The equality of this divisor with the gcd below gives \(g=m\),
sufficient for \(m\ge2\). We henceforth have a nonplanar curve.

At each point use a regular local lift of \(X\) and a uniformizer
to define \(X'\). The common orders of the minors of
\(X\wedge X'\) give exactly the gcd of the two ramification
forms. Indeed two of these minors already give those forms up
to sign and units. Conversely, away from \(S\), modulo any
common local factor of the two forms, each of the pairs
\((U_i,V_i)\) has derivative proportional to itself because
it has some unit coordinate. Differentiating \(U_i^3-V_i^3=L_S\)
shows both proportionality factors equal \(L_S'/(3L_S)\).
At \(S\) the two maps are unramified. This works in every
chart, including infinity. It proves the claimed equality.

After removal of this common factor the tangent line map into the
Grassmannian has Plücker degree \(g\), since the minors before
division are sections of \(\mathcal O(2m-2)\). Let \(E\) be
its rank-two tautological subbundle of the trivial rank-four
bundle. Thus \(\det E=\mathcal O(-g)\), and the line
\(M=\mathcal O(-m)\) spanned by \(X\) is a subbundle with
\(E/M=\mathcal O(m-g)\).

## Residual intersection on each tangent

The generic tangent line is not contained in the cubic. Indeed
a smooth cubic surface has only finitely many lines. One can
see finiteness directly from the normal bundle of a line on it,
which has degree \(-1\) by adjunction and hence no sections.
The parameter space of lines is projective and zero-dimensional.
If the generic tangent were contained, the curve would lie on
one fixed line.

Restrict \(F\) to \(E\). It vanishes doubly along \(M\)
because the tangent direction satisfies \(F(X,X,X')=0\).
In a frame \(X,Z\) of \(E\) this is just
\[
             F(uX+vZ)=v^2(3uF(X,Z,Z)+vF(Z)).
\]
Globally the residual linear factor is therefore a nonzero section
of \(E^*\otimes((E/M)^*)^{\otimes2}\). Using
\(E^*=E\otimes(\det E)^*\), it gives a nonzero section of
\(E\otimes\mathcal O(3g-2m)\), pointing to the third
intersection on the tangent. Removing all common zeros gives a
map \(Y\) of degree
\[
                         d\le3g-2m
\]
into the cubic surface. The map cannot lie in any fixed line.
Otherwise projection from that line gives a constant or nonconstant
map of degree at most \(m\) on the original curve. Its derivative
vanishes because every generic tangent meets the line. A constant
projection would put \(X\) in a plane, and a nonconstant one is
separable by the characteristic bound. The same argument excludes
constant \(Y\) by choosing a line through its value.
If \(Y=X\) generically then \(m=d\le3g-2m\), so \(g\ge m\)
already suffices.

## Comparing contact on the residual curve

Assume first \(Y\ne X\) generically.
The section \(X\wedge Y\) of
\((\det E)\otimes\mathcal O(m+d)\) has a zero divisor
of degree \(m+d-g\). We claim this divisor is contained with
multiplicity in the zero divisor of
\[
                         F(Y,Y',Y').
\]
Indeed at a zero choose the frame above and write
\(Y=\alpha X+\beta Z\) with \(\alpha\) a unit. The local
defining factor is \(\beta\). The residual intersection formula
gives \(3\alpha F(X,Z,Z)+\beta F(Z)=0\).
Modulo \(\beta\) one therefore has \(F(X,E,E)=0\).
Moreover \(Y'\) belongs to \(E\) modulo \(\beta\), since
\(X'\) belongs to \(E\). This proves the claimed divisibility,
including at coincident ramification points.

The expression \(F(Y,Y',Y')\) is a global section of
\(\mathcal O(3d-4)\), by the chain rule and the identities
\(F(Y,Y,Y')=F(Y)=0\). Provided this section is nonzero, we have
\[
             m+d-g\le3d-4,\qquad
             m-g+4\le2d\le6g-4m,
\]
as required.

## A rational curve cannot have triple tangent contact everywhere

It remains to rule out \(F(Y,Y',Y')=0\) identically.
Here \(d<p\) in positive characteristic whenever the claimed
inequality fails, because \(d\le3g-2m<(m+12)/7\) and \(m\ge2\).
Adjoin square roots of all nonzero coordinate functions of a
rational lift of \(Y\), a separable extension, and put
\(Z_i=Y_i^{3/2}\) with arbitrary choices of signs. Then
\(Z\) lies on the smooth quadric
\(Q=Z_0^2-Z_1^2-Z_2^2+Z_3^2=0\). Its tangent satisfies
\[
             Q(Z')=\tfrac94 F(Y,Y',Y')=0 .
\]
The image is nonconstant with nonzero derivative since the squares
of coordinate ratios are cubes of ratios on the original line,
one of which is nonconstant and separable. On a smooth quadric
this condition says that one ruling parameter has zero derivative.
Indeed in Segre coordinates \((1,u,v,uv)\) the determinant
of the derivative matrix is \(-u'v'\).

In positive characteristic the parameter with zero derivative
is constant as well. To check this without any inseparability
assumption on the image, at most four square roots were adjoined,
so the covering degree is at most 16. On the covering curve
the degree of the map \(Z\) in the quadric embedding is
\(3d/2\) times this covering degree, by squaring coordinates.
Each ruling parameter has degree at most this value. In fact
we may scale a nonzero coordinate of \(Y\) to one, so at most
three square roots are needed and the bound is \(12d\).
The sign-change group of the square root extension acts by
coordinate sign changes on the quadric and preserves the image.
Exactly one ruling parameter varies separably, so the group
preserves each ruling family. A sign change in one coordinate
interchanges the families: a generic line and its reflected
line are distinct and meet at the fixed hyperplane. Thus every
group element has even sign parity. With one coordinate already
scaled to one, the group has order at most four. This improves
the degree bound to \(6d\). If \(m\ge5\) and (1) fails then
\(6d<6(m+12)/7\le3m\). For \(m=2,4\), the inequality
\(d<(m+12)/7\) allows at most \(d=1,2\) respectively, and
again \(6d\le3m\). Hence in all cases the image lies on a
single ruling line.

On that line the four coordinates are linear forms in one
parameter. If there are at least three distinct projective classes
of nonzero forms, choose three representatives \(l_1,l_2,l_3\).
The parameter \(l_1/l_2\) is rational on the original line:
both its square and the square of \(l_3/l_2\), a linear function
of it with both coefficients nonzero, are rational there.
The squares of both ratios are cubes of rational functions.
Each of the three corresponding fibers of \(l_1/l_2\) therefore
has all multiplicities divisible by three. This is impossible by
Riemann–Hurwitz for a separable map, since each fiber costs at
least two thirds of its degree. Separability follows from the
nonzero derivative on the ruling line. With at most two classes,
the corresponding \(Y_i\) are proportional within each class,
so \(Y\) lies on a line. This too was excluded above.
