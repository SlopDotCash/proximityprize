# At most 17 successful parameters on any Cauchy line

In the [Cauchy test for a marked union](quarter-cauchy-ramification.md)
let \(N=3m\), with \(3\nmid m\), in characteristic \(p>2N\).
Work over the algebraic closure. Fix the union and the parity
polynomial \(B\). **Every projective line** in the linear space of
condition 1 contains **at most 17** projective vectors with no zero
entries passing the two cube-fiber test of condition 2.

At the [first-prime quarter-rate successor](quarter-successor-split-pencil.md)
\(m=268435454\). In particular, for every fixed parity profile with
\(\lceil\deg(B)/2\rceil\ge m-2\) there are at most 17 successful
vectors up to scaling in the entire kernel, by the dimension bound.
This includes all maps having distinct simple critical points.
Each such vector gives just one unordered partition. Indeed there
can be just two cube fibers by Riemann–Hurwitz, since each costs
at least \(2N/3\) ramification. The cube root after sending their
targets to zero and infinity is unique up to scaling and inversion.
The pole fiber of the original function therefore has just one
induced splitting into three fibers. This result leaves open
whether any such profile on any union occurs at the named prime.

## A rational curve of critical values

Take any nonempty finite collection of successful parameters on the
line. Choose an affine coordinate \(u\) making all of them finite,
writing the vectors as \(v_0+u v_1\). Put
\[
 f_j(X)=\sum_{i\in S}\frac{v_j(i)}{X-i},\qquad
 G_u=H_0+2u H_1+u^2 H_2
     =-\sum_{i\in S}\frac{B(i)(v_0(i)+u v_1(i))^2}{X-i}.
\]
The derivative identity in the Cauchy test gives
\[
 H_0'=B f_0^2,\qquad H_1'=B f_0f_1,\qquad H_2'=B f_1^2 .
\]
Let \(z=-f_0/f_1\), \(t=G_{z(X)}(X)\), and \(d=\deg z\).
The functions \(f_0,f_1\) are independent by their residues.
Their numerators over the locator of \(S\), after division by
their common factor, form a pencil of degree \(d\). There is no
common zero at a marked site because one vector has no zero entries.
The ratio has zero derivative at each marked site as a projective
map, by the two-jet relation in the Cauchy test. Consequently
\[
                 N/2+1\le d\le N-1.
\]
The upper bound also ensures separability. The polar divisor of
\(t\) is bounded by twice that of \(z\). Indeed, after clearing
the denominator of \(z\) squared, each simple pole of the \(H_i\)
cancels since the corresponding residue is proportional to the
square of the vanishing linear combination of \(v_0(i),v_1(i)\).
Equivalently, on a neighborhood where \(z\) has a pole, use
\(t/z^2\) and the reciprocal coordinate. These assertions include
infinity since all \(H_i\) are regular there.

The image of \((z,t)\) may have a nontrivial covering degree \(e\).
Take a parameter \(Y\) for its normalization by Lüroth's theorem.
In fact
\[
                K(z,t)=K(H_0,H_1,H_2).
\]
Indeed \(z=-H_1'/H_2'\), an identity of ratios of differentials,
so the left side lies in the right. For the reverse containment
differentiation with respect to \(z\) in the separable function field
gives
\[
 \frac{dt}{dz}=2H_1+2zH_2,\qquad
 \frac{d^2t}{dz^2}=2H_2 .
\]
Here the omitted terms vanish by the derivative identities above.
These equations recover all three \(H_i\), and show that \(t\)
cannot be constant.

Write \(Y=U(X)\) and use the same symbols for the descended functions.
Each successful \(G_u\) on the original line has degree \(N\),
so the descended function has degree \(h=N/e\). Its poles form
a fixed set \(\Pi\) of \(h\) simple poles, with full unramified
preimage \(S\). Indeed any one successful function exhibits this
set, and each \(H_i\) has poles supported there and at most simple.
On the quotient line let \(a=d/e\), the new degree of \(z\).
We have
\[
 h/2<a<h,\qquad (t)_\infty\le2(z)_\infty .
\]
For a successful finite parameter \(u\), the ramification divisor
of the descended map is
\[
 D+2 z^*(u),\qquad
 D=\operatorname{div}(dH_2)+2\Pi-2(z)_\infty,\qquad
 \deg D=2h-2-2a.
\]
Indeed \(dG_u=(u-z)^2dH_2\). The fixed divisor \(D\) is
effective, since both \(dH_2\) and \(dH_0=z^2dH_2\) have poles
bounded by \(2\Pi\). All derivatives used here descend since
the maps have degree less than the characteristic.

We may exclude \(h=3\). Otherwise \(H_0,H_1,H_2\) modulo constants
are a basis of the functions with at most simple poles on three
sites modulo constants. Independence follows from the three
derivative identities and the nonconstant ratio \(z\). Taking all
three poles finite, the resulting derivative space would have
basis \((Y-c_i)^{-2}\), one per pole. Its six pairwise products
with repetitions are independent. In any relation the poles of
order four first eliminate the squares. Clearing denominators
then leaves three independent translated quadratics \((Y-c_i)^2\).
This contradicts \(H_0'H_2'=(H_1')^2\).

## When the two cube fibers descend

If \(3\nmid e\), both special fibers of the original function
are still cube fibers downstairs. Otherwise a point with local
degree not divisible by three would require every local degree of
\(U\) above it to be divisible by three. This would force
\(3\mid e\). The two fibers therefore require ramification
at least \(4h/3\), of which at least \(2M\) comes from the
moving divisor, where
\[
                     M=a-h/3+1.
\]
Here \(3\mid h\), so \(h\ge6\).

Consider the image curve of \((z,t)\) in
\(\mathbf P^1\times\mathbf P^1\). Its normalization is the
\(Y\)-line by construction. To account exactly for the points
at infinity replace \(t\) in this image by \(T=t+\lambda z^2\).
Choose a constant \(\lambda\) avoiding cancellation of the order
\(2j\) term of \(T\) at every pole of \(z\) of order \(j\).
This is a finite list of exclusions, so the new bidegrees are
\(a,2a\). The arithmetic genus is \((a-1)(2a-1)\).

On a smooth surface a point of multiplicity \(w\) costs
\(\binom w2\) in arithmetic genus on blowing up, by adjunction
for the strict transform. At \((\infty,\infty)\) the local orders
of \((1/z,1/T)\) on each branch are \(j,2j\), so the total
multiplicity is \(a\). After blowing up, all these branches still
pass through one point with orders \(j,j\) in coordinates
\((1/z,z/T)\). A second blowup leaves arithmetic genus
\[
             (a-1)(2a-1)-2\binom a2=(a-1)^2.
\]
This bounds what remains available at finite parameter values.
There the change from \(t\) to \(T\) is a local isomorphism.

Each preimage \(Y_0\) in the moving part of
either special fiber has \(z(Y_0)=u\), and \(t(Y_0)=G_u(Y_0)\)
equals the corresponding special target. These targets are finite
since the original poles are simple. None of the \(H_i\) has
a pole at such a point. The branch of the image curve there
has multiplicity equal to the local degree \(j\) of \(z\).
Indeed \(t-t(Y_0)\) vanishes to order at least \(j\):
\(G_u-G_u(Y_0)\) has order at least \(2j+1\) there, and
\(t-G_u\) is divisible locally by \(z-u\).

For each of the two special fibers of each parameter let \(R\)
be the sum of these local degrees there, and let \(C\) be the
degree of the part of \(D\) on the same fiber. Thus
\(2R+C\ge2h/3\). Distinct parameters give distinct image points,
and each of the two points at a parameter has multiplicity at
least the corresponding \(R\). Blowing them up leaves nonnegative
arithmetic genus. Hence
\[
                 \sum R(R-1)\le2(a-1)^2.
\]

There is a second constraint on the same fibers. For each fixed
critical point \(w\) in \(D\) consider the function
\[
        t-H_0(w)-2zH_1(w)-z^2H_2(w).
\]
The point \(w\) is outside \(\Pi\) since the poles are simple.
The displayed function has pole divisor bounded by \(2(z)_\infty\)
and is nonzero since a quadratic expression for \(t\) with constant
coefficients would make \(H_2\) constant. Every time a special
fiber contains \(w\), this function vanishes to order at least
\(j\) at each moving point of that fiber. Indeed both \(t\) and
the quadratic using \(w\) agree with the special value modulo
\(z-u\), including when the moving point equals \(w\).
Moving points for different parameters are disjoint. Weighting
the zero counts by the multiplicities in \(D\) gives
\[
                      \sum R C\le 2a(2h-2-2a).
\]
Combine the two inequalities to obtain
\[
 (2h/3-2)\sum R
    \le 2\sum R(R-1)+\sum RC
    \le 4ah-12a+4 .
\]
Each parameter contributes at least \(a-h/3+1\) to \(\sum R\).
Eighteen parameters would contradict the last bound since
\[
 18(2h/3-2)(a-h/3+1)-(4ah-12a+4)
       = 4(h-3)(2a-h+3)-4 >0 .
\]
There are at most 17 parameters.

## When three divides the covering degree

Now \(3\nmid h\). In each special fiber downstairs at least one
local degree is not divisible by three. Every such exceptional
point is itself the target of a cube fiber of \(U\). There are
at most two by Riemann–Hurwitz, so there is exactly one in each
special fiber, and the same two quotient points \(b,c\) serve
for every parameter. They are outside \(\Pi\).

Each special fiber has at most \(1+(h-1)/3\) distinct points.
Consequently at least
\[
                  M'=a-h/3+1/3
\]
of the degree of \(z^*(u)\) lies in these two fibers, by subtracting
the degree of \(D\) as before. For \(w=b,c\), consider
\[
       t-H_0(w)-2zH_1(w)-z^2H_2(w).
\]
This function has pole degree at most \(2a\). It is nonzero
because a constant-coefficient quadratic in \(z\) would give
constant \(H_2\) by the second derivative identity. At each
of the counted points in the fiber containing \(w\) it vanishes
to order at least the local degree of \(z\), by the same local
comparison as above. Therefore the number of parameters times
\(M'\) is at most \(4a\). Since \(M'>a/3\), there are fewer
than twelve. This proves the claimed bound in both cases.
