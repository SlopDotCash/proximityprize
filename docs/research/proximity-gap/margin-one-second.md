# The second budget at margin one

Use the [margin-one setting](margin-one.md) with \(n=3m+2\ge2^{30}\), \(5\le d=k-1\le m\), \(t=m+d+1\), \(e=2m+1-d\). Assume \(q>4n\) and \(p>4n\), or the weaker hypotheses there. The conclusions at tolerance \(2^{-128}\) apply in particular to all smooth domains at odd dyadic exponents \(\nu\ge31\) in the specified budget.

**Theorem.** If \(3d>2m+3\), then the bad count is at most \(2e+3\). Thus at budget \(B=2e+3\) the first failing count is \(e+1\), at every positive width. At rate one quarter and \(n=2^\nu\) for odd \(\nu\ge31\), this resolves the budget
\[
 B=(5n+26)/6,\qquad e+1=(5n+20)/12.
\]
It leaves \(B=2e+2\) subject to the single-locator condition of the linked note.

## Two outsiders force too many common private hits

Suppose the bad count is at least \(2e+4\), and select one nonjoint witness at each bad label. Apply the overrun argument of the linked note to any \(2e+3\) of these. It supplies two heads of core sizes \(t-1\) each, meeting in \(d-1\) sites. Keep these two heads fixed for the entire family. Each whole head carries at most \(e+1\) selected points. There are therefore at least two selected labels whose points are off both heads.

Write \(A,B\) for the private core parts, each of size \(m+1\), \(C\) for the common part of size \(d-1\), and \(E\) for the exterior of size \(m+1-d\). Let \(D\) be the monic locator of \(C\), identifying sites with their grid values. Subtract the first polynomial pair from the received word and from the two heads, and subtract its scalar combination from each witness. These shifts preserve all agreement and nonjointness tests. The first head becomes zero, and the second has form \(D(U,V)\) with \(\deg U,\deg V\le1\).

The polynomials \(U,V\) are independent. In fact, if dependent, their common direction is constant, and at most one scalar across both heads can use a fresh site on the opposite core. The assigned population on the chosen two heads in the extraction is then at most \(2|E|+1\). This contradicts the overrun, since even the third head or all residual labels together contribute at most \(e+1\), and
\[
  2|E|+1=2m+3-2d=e+2-d<e+2.
\]
Equivalently, the same calculation excludes this case before introducing the extra labels.

For each outsider \(i\) of scalar \(z_i\), let \(P_i\) be its shifted witness, \(U_i=U+z_i V\) and \(Q_i=P_i-DU_i\). The exterior bound is exact,
\[
  t=|E|+2d.
\]
Thus the outsider hits all of \(E\), exactly \(d\) sites in each private part and none of \(C\). Neither \(P_i\) nor \(Q_i\) is identically zero since the point is off both heads. They are scalar multiples of the degree-\(d\) locators of their private hits in \(A,B\), respectively. In particular they are coprime.

For any two distinct outsiders define
\[
 J_{ij}=P_i U_j-P_j U_i=Q_i U_j-Q_j U_i.
\]
This polynomial has degree at most \(d+1\). It is nonzero. Indeed \(D J_{ij}=P_jQ_i-P_iQ_j\), so vanishing would identify the reduced rational functions \(P_i/Q_i=P_j/Q_j\). Coprimality forces the pairs to be proportional over the field, hence \(U_i,U_j\) proportional, contradicting independence and \(z_i\ne z_j\).

The [Lean proof of the intersection bound](../../../ArkLib/Research/ProximityGap/Frontier/MarginOneIntersection.lean)
uses an equivalent nonvanishing argument. After ordering the two labels,
\(U_i\) is nonconstant and has a root \(x\) with \(U_j(x)\ne0\).
If the determinant vanished identically, evaluating its two expressions
at \(x\) would force \(P_i(x)=Q_i(x)=0\), contradicting disjointness.
The [tight pair calculation](../../../ArkLib/Research/ProximityGap/Frontier/MarginOneAccounting.lean)
is also in Lean. The extraction from an arbitrary received word and
the operational application here remain written proofs.

Every common private hit is a root of \(J_{ij}\), hence the two private hit sets, each of size \(2d\), meet in at most \(d+1\) sites. They lie in the same \(2m+2\) sites. Consequently
\[
  4d-(2m+2)\le d+1,\qquad 3d\le2m+3.
\]
This proves the count bound by contradiction. At \(e+1\) the ordinary two-head attack gives \(2(e+2)=2e+4\) bad labels. Indeed its defining size is \(t-2=m+d-1\ge k\), and its required common locator degree is \(\max(0,2(t-2)-n)\le k-2\). Thus monotonicity gives the first failing count and the safe radii are precisely those below \((e+1)/n\). For \(k=n/4\), \(3d-2m-3=(n-56)/12>0\).

For the lower rates a [projective locator test](margin-one-projective.md)
eliminates the received pair from the decision problem. It bounds the
number of outside directions by four at rate one eighth and nine at
rate one sixteenth. The existence problem at those rates remains open.
