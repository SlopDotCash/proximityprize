# Scalar-dependent pole choices reduce to one common pole

This written obstruction concerns supported transfers from an arbitrary scalar list. It addresses rational rules for the **whole** received words. It does not assert that arbitrary MCA witnesses must admit such rules.

## Criterion

Let \(F=\mathbb F_q\), \(1\le k<t\), let \(D\subset F\) consist of distinct field elements and let \(y\) have at least two distinct polynomial approximants of degree at most \(d=k-1\), each hitting at least \(t\) sites. Fix marked supports \(S_i\) of size at least \(t\) for distinct source rows \(f_i\) of degree at most \(d\) agreeing with \(y\) there. Suppose a family of \(M\ge3\) such rows has two words \(u,v\) and distinct labels \(\lambda_i\in F\) satisfying the following.

* On \(S_i\), the fold \(w_i=u+\lambda_i v\) agrees with a polynomial \(p_i\) of degree at most \(d\), with no joint explanation for \(u,v\).
* On all of \(D\), one has \(Q_iw_i=A_iy+C_i\) for polynomials with \(Q_i\) nowhere zero on \(D\), \(r_i=\deg Q_i\), \(\deg A_i\le r_i\), \(\deg C_i\le d+r_i\). These polynomials may be chosen independently for different labels. Require all denominators to split over the field.
* The count \(M\) exceeds the sum of the two smallest denominator degrees. For each triple of distinct indices, the sum of its three \(r_i\) is at most \(t-k\).

Then there is a single external point \(z\in F\setminus D\) and an order \(j\ge0\) such that the following hold.

1. All rows, with at most one exception, have a common length-\(j\) Taylor prefix at \(z\). The coefficients of \((X-z)^j\) among these rows are pairwise distinct.
2. If there is an exceptional row it differs from the prefix in some earlier coefficient. In particular there is no exception when \(j=0\).

One may take \(j\) strictly less than the largest root multiplicity in the two denominators of smallest degree. Thus for squarefree denominators the evaluations at a single ordinary external DEEP point separate all rows. This includes moving simple poles when \(t\ge k+3\), even when a different point was proposed for each label.

Conversely a prefix of this form gives an actual transfer if \(j+1\le t-k\) and there are at most \(q\) rows. Its denominators have degree \(j+1\), hence obey the triple condition if \(3(j+1)\le t-k\).

In particular, fix a uniform degree bound \(r\ge1\) with \(t\ge k+3r\) and \(2r<M\le |F|\). A supported transfer of the indicated rational form with all \(r_i\le r\) exists **if and only if** the prefix condition holds for some \(0\le j<r\). Taylor coefficients here are coefficients in the power basis about \(z\), without factorial division.

## Proof

Write \(a_i=A_i/Q_i\), \(b_i=C_i/Q_i\). In any triple take the relation \(\sum c_i(1,\lambda_i)=0\), with all three coefficients nonzero. Clearing the three denominators in the corresponding relation \(\sum c_i w_i=0\) gives \(Ay+C=0\) on the domain, with \(\deg A\le\sum r_i\) and \(\deg C\le d+\sum r_i<t\). Substituting each of the two original approximants on its hits shows that \(Af+C\) vanishes identically for both. Thus \(A=C=0\) identically. All these relations hold separately for \(a_i,b_i\) as rational functions. Solving at the two labels of smallest denominator degrees yields
\[
 a_i=a_0^*+\lambda_i a_1^*,\qquad b_i=b_0^*+\lambda_i b_1^*.
\]
The starred functions have no poles in \(D\) and their pole orders at infinity are at most zero for \(a\) and \(d\) for \(b\). Moreover \(Q_i p_i=A_i f_i+C_i\) holds identically by the degree bound and the marked hits.

For each row \(i\) consider the vector of rational functions
\[
 W_i=(a_0^*f_i+b_0^*,a_1^*f_i+b_1^*).
\]
It evaluates to \((u,v)\) on \(S_i\). If it has no finite pole it consists of polynomials of degree at most \(d\), excluded by nonjointness. Moreover its polar part at any pole lies along the line spanned by \((-\lambda_i,1)\), since the contraction with \((1,\lambda_i)\) equals \(p_i\). Every finite pole belongs to the union of the two chosen denominators. The row count guarantees a point \(z\) where at least two rows have a pole.

Put \(a=(a_0^*,a_1^*)\). It must have a pole at \(z\), for otherwise all rows have identical polar parts there, impossible for two different labels with a pole. Write its pole order as \(l\), its leading vector as \(A\ne0\), and let \(s\) be the maximum pole order of any \(W_i\) at that point. Then \(1\le s\le l\), since \(W_i-W_h=a(f_i-f_h)\) would otherwise force every row to share the same nonzero coefficient at order \(-s\).

Choose a row \(h\) reaching the maximum. All differences \(f_i-f_h\) vanish to order at least \(j=l-s\). Let \(c_i\) be the Taylor coefficient of \(f_i\) at degree \(j\). The coefficients at order \(-s\) of \(W_i\) are \(V+A(c_i-c_h)\), where \(V\ne0\) is the one for \(h\). If \(V,A\) are independent these vectors are all nonzero and the \(c_i\) are distinct because the polar lines are. This gives the conclusion with no exception.

Otherwise all these vectors lie on the one polar line for \(h\), and all except that of \(h\) must be zero. Thus \(h\) alone has order \(s\). Among the remaining rows at least one still has a pole. Let the new largest order be \(s'<s\), and repeat with these remaining rows. Their new leading vector cannot be proportional to \(A\), since that is the polar line of \(h\). The independent case therefore applies and separates all remaining rows at degree \(l-s'\). The omitted row differs earlier at degree \(l-s\), proving both assertions.

## Converse

Write \(T=X-z\), let \(P\) be the common prefix of degree below \(j\) in \(T\), and use the word \(U=(y-P)/T^{j+1}\). On the regular rows it is represented by a rational function with at most a simple pole, of coefficient \(c_i\). If there is no exception use \(V=1/T\). Otherwise let \(f_e\) be the exceptional row and let \(a<j\) be its first deviation from the prefix. Use
\[
 V=(y-f_e)/T^{a+1}.
\]
On the regular rows the coefficient of its simple pole is the same nonzero scalar \(b\), taking \(b=1\) in the no-exception case. Thus \(U-(c_i/b)V\) is polynomial of degree at most \(d\) on each regular support. The word \(V\) itself is not represented there by such a polynomial. Clearing its denominator would give an identity of degree at most \(d+j+1<t\) with a nonzero polar coefficient.

On the exceptional support \(V\) vanishes and \(U\) cannot be so represented, by the same identity argument. Thus the projective bad directions are all distinct. There are \(q+1\) projective directions. Choose the second row direction in an unused direction and the first in any independent one. Each selected bad direction is now a nonzero multiple of \((1,\lambda_i)\), so the new finite labels are distinct. Changing basis preserves nonjointness. All these linear combinations satisfy the required whole-domain rules. With common denominator \(T^{j+1}\), the numerators of \(U,V\) are respectively \(y-P\) and either \(T^j\) or \(T^{j-a}(y-f_e)\). Hence the multiplier degrees are at most \(j\) and the additive degrees at most \(d+j+1\).

The criterion supplies an extra test when almost all evaluations have a common prefix at one point. It does not exclude a rigid list with external collisions and no such large common prefix. The necessity argument uses the global rational representations and does not apply to arbitrary choices of words.

## The one exceptional row can matter

The [finite checker](../../../scripts/probes/probe_mca_split_poles.py) computes the rank of the full system of support equations after subtracting the first row. It tests every label on each marked set by Newton interpolation at five sites and verifies that the second word alone has no such interpolant.

Consider \(F=\mathbb F_{257}\), \(D=F^\times\), \(k=5\), \(t=88\). Use the three source polynomials
\[
 0,\qquad P=-8X(X^2+1),\qquad Q=(X-1)^4-16,
 \qquad R=Q-P=(X+1)^4-16.
\]
Since \(16^2=-1\) in the field, the physical root sets of \(P,Q,R\) are respectively \(\{\pm16\}\), \(\{1\pm2,1\pm32\}\), and \(\{-1\pm2,-1\pm32\}\). These sets are disjoint. At each such site mark the two equal rows, assigning the common value to the center. Partition the other 246 sites into three sets of 82 and mark one respective row there, assigning its value. The three hit counts are 88, 88 and 90.

On these fixed supports take any compatible tuple of degree at most five with an arbitrary common center. Subtract its first polynomial from all rows. The third polynomial is \(AQ\) and the third minus the second is \(BR\) for affine \(A,B\), by the four roots in each case. At the two roots of \(P\) in the domain the second polynomial vanishes and \(Q=R\ne0\), so \(A=B\) by interpolation. Thus the translated tuple is exactly \((0,AP,AQ)\). Its first two evaluations agree at the sole finite external point zero. Its first two degree-five coefficients also agree, so projective infinity does not work either. Even simultaneous compatible deformations on the same marks fail this test.

At zero the first two original rows instead have equal constant term and distinct coefficients of \(X\). The exceptional row satisfies \(Q(0)=-15\ne0\). The criterion with \(j=1\) gives all three bad directions. Concretely take
\[
 U=y/X^2,\qquad V=(y-Q)/X.
\]
The first support is explained by \(U\), the second by \(U+(8/15)V\), and the third by \(V\), with nonjointness as in the converse. To make all labels finite use the pair \((U,U+V)\), with labels \(0,8/7,-1\), respectively. Only sufficiency is used here, since three rows need not satisfy the row-count condition for necessity with degree-two denominators. No budget specialization is asserted by this example.

## Scope

Cancelling a common prefix with no exceptional row is already the common-root division in the [scalar pencil argument](mca-scalar-pencil.md). The exceptional case permits one more projective label when one row branches off earlier. This is different from assigning different parts of an on-domain fibre to several labels in the [BLS pole-derivative construction](mca-pole-derivative.md). Here all poles are external and each witness keeps its specified marks. The fixed-multiplier classification concerns a different hypothesis, namely a common multiplier and a full affine span. The example shows a strict gain over [simultaneous external evaluation](forced-vandermonde.md) on fixed supports. It does not exclude other constructions using changed supports or a physical-site pivot.

In particular if \(M=B+1\), the sufficient prefix condition contradicts MCA safety directly, including at positive interleaving width by repeating the received pair. No improvement of a numerical sponsor threshold follows without finding the required rows. In the absence of any positive-length prefix shared by all but one row, allowing the stated split denominators gives only the ordinary external evaluation test.
