# A divisibility test for any two partitions of the same union

Let \(p\equiv2\pmod3\) be prime and \(p>\max(4m,m^2)\).
Fix \(S\subset\mathbf F_p\) of size \(3m\). Count unordered
partitions of \(S\) into three complete simple fibers of one
degree-\(m\) rational map, varying the map. Use the
[trigonal curve and polynomial](quarter-split-trigonal.md)
\(C:y^3=L_S(x)\), with Frobenius polynomial \(G(T^2)\).
Set \(A=G''(-p)/2\). If there are at least two partitions,
then
\[
        m^2-t^2\ \mid\ A
        \qquad\text{for some integer }0\le t\le m/2 .
\]
If \(A\ne0\), then there are at most **three** partitions.
Three requires \(m\) even and \(3m^2/4\mid A\).
Exactly two requires a divisor from the displayed test with
\(t<m/2\). These restrictions apply at the first designated
quarter-rate successor without any assumption of a symmetry
of the union or a choice of parity profile. The unrestricted
existence question remains open.

## The two quotient maps give an embedding

Use a marked point as base point on \(C\). From each partition
obtain a map \(f:C\to E\) of degree \(m\), equivariant for the
cubic automorphisms \(\delta\), as in the
[differential proof](quarter-critical-uniqueness.md). Translate its
base point value to the origin by a fixed point of \(\delta\).
All maps are defined over the prime field. Write \(F=f_*\)
on the Jacobian \(J\) and similarly \(G_1=g_*\) for a second
partition. The cross pairing \(FG_1^\vee\) is self-dual by the
same proof, and hence multiplication by an integer \(t\).
Indeed twice the pairing is multiplication by
\(\deg(f+g)-2m\), and this integer must be even by evaluating
on two-torsion. Changing the sign of \(g\) allows \(t\ge0\).

The two sums \(f\pm g\) are nonconstant since the partitions
differ. Each has degree at least \(m\) by the three fixed point
capacity of every equivariant map, so \(2m-2t\ge m\).
In particular the matrix
\[
 M=\begin{pmatrix}m&t\\t&m\end{pmatrix}
       =\Phi\Phi^\vee,\qquad
 \Phi=(F,G_1):J\to E^2,
\]
has positive determinant \(D=m^2-t^2<p\).
Thus \(\Phi\) is surjective and the kernel of
\(\Phi^\vee\) is finite of order prime to \(p\).

We show \(\Phi^\vee\) is injective. The four maps
\(F,G_1,F+G_1,F-G_1\) have connected kernels. For the first
two this is [optimality](quarter-split-trigonal.md#minimum-degree-of-an-equivariant-elliptic-quotient).
For the other two use the
[sum and difference argument](quarter-split-involution-levels.md#the-mixed-label-case).
Specifically the maps on the curve have nonconstant labels at
the marked points, as otherwise the two partitions agree. The
maps have degrees at most \(3m\). After factoring through the
quotient by the connected kernel the first stage has degree
at least \(m\), hence the final equivariant isogeny has degree
at most three. A kernel of order two cannot be preserved by
the order-three action, and a kernel of order three would be
the entire fixed group, making the labels constant. Thus the
isogeny is trivial. Dually \(\ker\Phi^\vee\) meets the two axes
and both signed diagonals trivially.

If this kernel were nontrivial, choose a prime \(\ell\) with
nonzero \(\ell\)-torsion in it. Projecting to the axes gives
isomorphic nonzero subspaces of \(E[\ell]\), stable under
Frobenius and \(\delta\), with an intertwining isomorphism.
At \(\ell=3\) a stable line can only be the unique fixed line of
\(\delta\), since \(\deg(1-\delta)=3\). The fixed line in
either a stable line or the entire space must map onto itself.
Its only automorphisms are the two signs, contradicting the
diagonal test. For \(\ell\ne3\) the eigenlines over an algebraic
closure are distinct and exchanged by Frobenius. Hence the
two subspaces are both full and the isomorphism is scalar over
\(\mathbf F_\ell\).

The kernel would therefore contain \(\{(P,cP):P\in E[\ell]\}\)
for some scalar \(c\). Choose signed representatives \(a,b\)
of \(1,c\) with absolute value at most \(\ell/2\).
The map \(aF^\vee+bG_1^\vee\) factors through multiplication by
\(\ell\), so its dual is \(\ell H\) with \(H:J\to E\)
equivariant. Its degree on the curve is
\[
          (m a^2+2tab+m b^2)/\ell^2\in(0,3m/4].
\]
Here equivariance follows by cancellation of multiplication
by \(\ell\) on homomorphisms, and the degree formula follows
by duality. This contradicts the fixed point capacity, proving
injectivity.

## The level and the count

The kernel \(K\) of \(\Phi\) is connected by duality and
contains \(\Phi^\vee(\ker M)\) of order \(D^2\), by Smith
normal form. Frobenius squared acts as \(-p\) on this subgroup,
since the embedding is over the prime field. The Frobenius
polynomial of \(K\) is \(W(T^2)\) with
\(G(U)=(U+p)^2W(U)\). The determinant of Frobenius squared
plus \(p\) on its Tate module is \(W(-p)^2=A^2\). This is
divisible by \(D^2\), by applying Smith normal form separately
at each prime dividing \(D\) to the endomorphism of the integral
Tate module. In fact its kernel on the corresponding primary
torsion contains the full primary subgroup just exhibited.
This proves the level test.

If \(A\ne0\), then \(K\) has no nonzero prime-field homomorphism
to \(E\), whose Frobenius polynomial would divide that of \(K\).
Thus every third partition gives a map factoring through \(\Phi\).
Both endomorphism coefficients commute with \(\delta\) and
Frobenius by surjectivity, hence are integer scalars by the
same argument as for the cross pairing. The possible maps
correspond to integer pairs with
\[
                   m(a^2+b^2)+2tab=m.
\]
If both entries are nonzero, \(a^2+b^2-|ab|\ge1\), with
equality only when both have absolute value one. This requires
\(2t=m\) and opposite signs. Thus there are at most three
possibilities up to simultaneous sign. Conversely if \(2t=m\),
the difference \(f-g\) has degree \(m\) and gives a third
partition. It cannot duplicate either of the first two, since
maps from a given partition differ only by sign and translation
after requiring prime-field definition. To see this, the
permutations of the three fixed labels are all realized by
signs and translations by fixed points. Such a change matches
the normalized rational maps on the quotient by the locator
formula, and two lifts differ only by a cubic deck transformation.
Only the identity such transformation is defined over this
prime field. The claimed bounds follow.

## Six-site check

In the [order-16 check](quarter-split-trigonal.md#every-six-site-union-in-the-order-16-example),
the level \(A\) equals \(6p^2-3pa+b\) in the notation
there. Exactly 1,056 sets with two partitions have \(A=612\)
divisible by four. All 352 sets with three partitions have
\(A=459\) divisible by three. The 176 sets with four partitions
and 88 sets with six partitions have \(A=0\).
[Verification over the ten orbits](../../../scripts/probes/probe_quarter_union_level.py)
