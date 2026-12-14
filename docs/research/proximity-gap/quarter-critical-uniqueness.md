# One partition for a fixed critical divisor

Let \(S\subset\mathbf F_p\) be any set of \(3m\) sites,
where \(p\equiv2\pmod3\) and \(p>4m\). Consider unordered
partitions of \(S\) into the three complete simple fibers of
a rational map of degree \(m\). Even allowing coefficients over
the algebraic closure, **the full ramification divisor on the
source determines the partition uniquely**. Neither the critical
values nor their grouping are needed.

This applies at the [first undecided quarter-rate count](quarter-successor-split-pencil.md)
of the first designated prime. When every critical point is
simple, just prescribing the even-local-degree sites gives at most
one partition, strengthening the [three-partition bound](quarter-cauchy-three.md)
in that case. The latter still applies when two units of ramification
are left after fixing the parity profile. This is a constraint
on a possible pencil, not a decision on its existence.

## Differential comparison

Normalize each map to the targets \(0,1,\infty\). It is then
defined over the prime field, by taking a ratio of monic locators
and fixing the constant at any site of the third fiber. Use the
[elliptic construction](quarter-split-trigonal.md#minimum-degree-of-an-equivariant-elliptic-quotient)
with
\[
 C:\ y^3=L_S(x),\qquad E:\ v^3=u(u-1),\qquad
 f:C\longrightarrow E,\qquad (u,v)=(P/Q, b y/Q),
\]
where \(P Q(P-Q)=b^3 L_S\). Take smooth projective models
and use the point above infinity on \(E\) as origin.
The cube root \(b\) is unique in the prime field. The degree
of \(f\) is \(m\), and it is equivariant for the order-three
automorphism \(\delta\) multiplying the cubic coordinate by a
fixed primitive cube root of unity. The differential
\(\omega=du/v^2\) on \(E\) is regular and nowhere zero, by
the local orders at zero, one and infinity. Its pullback is
\[
                 f^*\omega=\frac{P'Q-PQ'}{b^2}\frac{dx}{y^2}.
\]
The polynomial in the numerator, viewed as a binary form of
degree \(2m-2\), cuts out the full ramification divisor of the
normalized rational map. This follows by differentiating in
a chart with target value finite, exchanging numerator and
denominator at a pole, and using the reciprocal coordinate at
infinity. There is no wild ramification. Consequently if another
partition with elliptic map \(g\) has the same divisor then
\(g^*\omega=\lambda f^*\omega\) for a nonzero constant
\(\lambda\).

## The cross pairing is self-dual

Write \(F,G:J(C)\to E\) for the homomorphisms induced by
\(f,g\), and \(F^\vee,G^\vee\) for the duals under the
canonical principal polarizations. They satisfy
\(F F^\vee=G G^\vee=[m]\). Put \(T=F G^\vee\).
It is defined over the prime field and commutes with \(\delta\),
since cyclic automorphisms preserve the canonical polarizations
and the curve maps are equivariant.

In particular \(T=T^\vee\). Here is a direct verification on
the rational Tate module at any prime different from \(p\).
After extending scalars, \(\delta\) has the two distinct primitive
cube roots as eigenvalues. Indeed it satisfies
\(\delta^2+\delta+1=0\) in the endomorphism ring and has determinant
one by the Weil pairing. Frobenius conjugates \(\delta\) to its
inverse, so it exchanges the two eigenlines. Thus any linear map
commuting with both acts as a scalar. The adjoint for the alternating
pairing acts by the same scalar, so the dual acts identically to
\(T\). Faithfulness follows because a nonzero endomorphism has
finite kernel. This uses only the canonical duality and the Tate
module action, not an isogeny classification.

Pullback of invariant differentials along an Abel–Jacobi map
identifies the invariant differentials of \(J(C)\) with the
regular differentials on \(C\). Therefore
\(G^*\omega=\lambda F^*\omega\).
Pulling this equality back by \(F^\vee\) and \(G^\vee\)
respectively gives
\[
      (T^\vee)^*\omega=\lambda m\omega,\qquad
         m\omega=\lambda T^*\omega .
\]
Hence \(\lambda^2=1\).

One of \(f+g,f-g\) has zero differential. Its degree, with
constant maps assigned degree zero, is at most \(4m\) by the
parallelogram identity. Equivalently, expand
\((F\pm G)(F\pm G)^\vee\) and add the two identities.
A nonconstant inseparable map has degree at least \(p\),
so this sum or difference is constant. Thus \(g=\pm f+c\)
with \(\delta(c)=c\). The resulting automorphism of \(E\)
permutes the three fixed points of \(\delta\). Their inverse
images give precisely the same unordered partition on \(S\).
This proves the assertion.

## A consequence for symmetries

Any prime-field projectivity preserving both \(S\) and the
ramification divisor preserves the partition. In particular if
the full production map is indecomposable, such a nonidentity
projectivity has order at most two. In fact the permutation on
the three parts is faithful since an element in its kernel is a
deck transformation and the [geometric monodromy](quarter-split-pencil-pullbacks.md#a-primitive-factor-must-have-alternating-or-symmetric-monodromy)
has trivial centralizer in its sheet action. The symmetry group
is dyadic by the [subgroup-site bound](quarter-root-score-symmetry.md#the-production-subgroup-detects-projective-symmetries),
so it embeds as a group of order at most two in the symmetric
group on three letters.

Even without the indecomposability hypothesis, if **two distinct
involutions** preserve the unlabelled sites and the full
ramification divisor, then the pencil must factor through
a scaling or scaled reciprocal involution. Indeed the symmetry
group lies in the dyadic dihedral group and has order at least
four, so the permutation on the parts has a kernel of order
at least two. This yields the stated involution in the deck group.
