# The saturated two-head count in all dimensions through one third

This written argument uses [the logarithmic section bound](logarithmic-section-heights.md). It extends the [two-head window](uniform-two-head-threshold.md) through its margin-two step at length \(n\equiv1\pmod3\), without a lower restriction on the rate. In particular it covers the previously missing step at rate one eighth.

Let \(n=3m+1\ge2^{30}\), \(2\le k\le m+1\), \(d=k-1\), and fix any injective evaluation domain over a finite field of characteristic \(p>3n\). Put
\[
 t_0=m+k,\qquad J=n-t_0=2m-d,\qquad E=\lceil(n-k)/2\rceil .
\]
At every error count \(E\le e\le J\), the exact worst-case number of bad scalars is \(2(e+1)\). Write \(B=\lfloor |F|\varepsilon\rfloor\) for tolerance \(\varepsilon\). Thus for each budget
\[
 2E+2\le B\le2J+3
\]
the first failing count is \(\lfloor B/2\rfloor\). The real good radii are precisely those strictly below \(\lfloor B/2\rfloor/n\). This applies to every positive width by the scalar MCA identity.

At \(n=2^{30},k=2^{27}\), the exact numerator at \(e=581610155\) is **1163220312**. For \(B=1163220312,1163220313\) the first failure is **581610156**. In fact every finite field carrying a smooth domain of that length in the entire stated budget interval at tolerance \(2^{-128}\) meets the characteristic requirement, as shown below. This does not determine either nominated prime's open threshold.

The [Lean accounting lemmas](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedHeadAccounting.lean)
establish the numerical two-head and three-head bounds from occupancy
and pair inequalities. The interpolation, geometric inputs and attainment
in this note are written arguments. The [dyadic supplement](saturated-dyadic-supplement.md)
treats all large even exponents. The [adjacent case](margin-one.md)
has a different answer.

## Extraction

Suppose at least \(2e+3\) labels are bad. Select that many, one polynomial \(q_z\) of degree at most \(d\) per label \(z\), with a nonjoint witness on at least \(t=n-e\ge t_0\) sites. Use their full agreement sets with the received lines \(Y=L_x(Z)=u(x)+Zv(x)\). Use the usual weight \(\deg_X+d\deg_Y\).

Use a double interpolant of total \((Z,Y)\) degree at most 16, value degree at most four, and weight below \(2t_0-1\). The slots all have positive length since \(2t_0-1-4d\ge1\). Imposing the equation and its first partials in \(X,Y\) identically on each received line costs at most \(50n\) conditions. The surplus is
\[
 \sum_{i=0}^4(17-i)(2t_0-1-id)-50n=150t_0-140d-75-50n=10d+25>0.
\]
When \(d\le n/8\), use instead a simple interpolant of total degree 13, value degree at most three and weight below \(t_0\), with surplus \(50t_0-70d-14n>0\). Each choice contains every selected point \((z,q_z(X))\) over the coordinate function field, since each hit contributes a root with the imposed multiplicity. Choose a nonzero interpolant of minimal total \((Z,Y)\) degree over the original field under the indicated caps. There are **zero lost vertical labels**. Indeed, if an irreducible factor of value degree zero accounted for some selected \(z\), then the whole interpolant at \(Z=z\) would be the zero polynomial in \(X,Y\). Since \(z\in F\), division by \(Z-z\) takes place over the original field. It preserves the weight and value-degree bounds. Both imposed partials differentiate in variables other than \(Z\), so the divided identities follow by cancellation in \(F[Z]\). The reduced total degree contradicts minimality. Thus all selected labels are accounted for by at most four positive-value irreducible components over \(\overline F(X)\), at most three in the simple case. Take primitive representatives over \(\overline F[X]\). By Gauss’s lemma these divide the original polynomial over \(\overline F[X,Z,Y]\). Weight is additive under products by multiplication of the top weighted forms.

Here are uniform component bounds with deliberately loose constants. A component of value degree \(2\le b\le4\) has total degree at most 16 and weight \(W\le2t_0-2\). In the [logarithmic section estimate](logarithmic-section-heights.md#hypotheses-and-bound) use the actual weight and put
\[
 A=(2b-2)W-b(b-1)d,\quad G=16(2b-2)-b(b-1),\quad C_0=2AG+32W .
\]
Substituting \(W\le2m+2d\) gives respective bounds \(4m+2d,8m+2d,12m\) on \(A\) for \(b=2,3,4\). Each is below \(4n\). Also \(G\le96\), \(C_0\le1024n\), \(t_0^2-nd\ge n^2/12\) by completing the square in \(d\). For the characteristic condition we use a refinement explained just below. The label bound
\[
 G+16(2b-1)+16+
 \frac{2t_0(G+16)n+n(2C_0+16n)}{t_0^2-nd}
\]
is below 30000.

### Accounting for vertical discriminant factors

In the cited proof one can replace \(p>A\) by \(p>\deg_X H\) on the chosen reciprocal chart, retaining \(p>b\). Indeed the only use of the former condition is coprimality of the reduced nonvertical, nonhorizontal discriminant part \(H\) with \(UH_X\). Each irreducible factor of \(H\) depends on \(X\) and has \(X\)-degree below \(p\), so its derivative is nonzero and is coprime to that factor. The resultant degree bounds still use the original \(A\). Separability of the generic equation, tame lifting, and differentiation at repeated roots use \(p>b\).

For simple interpolation, \(W\le m+d\) gives \(A\le4m\) for \(b\le3\). For double interpolation, \(b=2\) is clear. If \(b=3\) and the cofactor has positive value degree then \(W\le2m+d\), so \(A\le8m-2d<3n\). Otherwise for \(b=3,4\) write the interpolant as \(F_0(X,Z,Y)D(X,Z)\), with \(F_0\) the component and \(\Delta=\deg_X D\le2m+2d-W\). Except for at most \(\Delta\) sites, \(D(x,Z)\ne0\). Canceling it in the equation and its \(Y\) partial at those sites shows that \(F_0(x,Z,Y)\) is divisible by \((Y-L_x(Z))^2\). Its binary discriminant therefore vanishes identically in \(Z\). These vertical factors persist after the reciprocal coordinate change since its center avoids the sites and clearing powers of the new coordinate are units there. Making the transformed polynomial primitive does not remove them, since the original primitive component stays nonzero as a polynomial in \(Z,Y\) at each transformed site. Consequently
\[
 \deg_X H\le A-n+\Delta\le 12m-(2b-2)\Delta-n+\Delta\le 3n-4<p.
\]
This verifies the needed refinement even when the characteristic does not exceed the full discriminant bound.

### Linear factors

A value-linear factor carrying \(M>30000\) labels must be an affine head \(Y=P+ZR\), with \(P,R\) polynomials of degree at most \(d\). Indeed, at a site on which its substitution of the received line is not identically zero there are at most 16 hits. Hence the identity sites number at least \(t_0-16n/M\). On each identity site the leading coefficient in \(Y\) is a nonzero polynomial in \(Z\) by primitivity, and at most 16 labels can miss. Of the labels take the 17 with fewest misses on these sites. Each misses at most \(16n/(M-16)\). Any three then agree together at more than \(d\) sites, since \(t_0-d=m+1\). Their affine determinant vanishes by degree, giving a common head through the 17 points. Restricting the factor to the head gives degree at most 16 with 17 roots, so irreducibility yields the head.

Assign each label to just one containing component. Call a component rich when it has more than \(n/1000\) assigned labels. Each rich component is an actual head. The remaining labels together number at most \(4n/1000\).

## Three collinear rich heads cannot occur

For a head \((P,R)\), its core consists of sites where both received words agree with this pair. Every assigned label needs at least one agreement off its core by nonjointness, and only one label on a given head can agree at any such site. Thus population \(L\) and core size \(c\) satisfy
\[
 L\max(1,t-c)\le n-c,\qquad L\le e+1.
\]
Every rich head has \(c\ge t-1000\). Distinct cores overlap in at most \(d\) sites.

Suppose three rich heads are collinear as polynomial pairs over \(F(X)\). Choose a common primitive polynomial direction \((a,b)\), of maximum degree \(r\), by dividing a nonzero difference by its gcd. All differences are polynomial multiples by coprimality, so core overlaps have size at most \(d-r\). Their union leaves at most
\[
 n-3(t-1000)+3(d-r)\le2998
\]
sites uncovered. On each head at most 2998 assigned labels use any fresh site outside the union. Every remaining label has a fresh site on another core, where it must cancel the direction \(a+zb\). At most one label makes this polynomial identically zero. Thus on each rich head choose a remaining label with nonzero cancellation polynomial. All its fresh sites are roots of that polynomial. This forces \(c\ge t-r\) on all three heads. The union now has size at least \(3(t-r)-3(d-r)=3(t-d)\ge n+2\), impossible.

For three noncollinear rich heads, the sum of the core sizes is at most \(n+2d\). Indeed their nonzero determinant of two differences has degree at most \(2d\). A site with two owners forces one root and a site with three forces a double root. Thus when \(d>n/8\), even three noncollinear rich heads are impossible since \(3(t-1000)>n+2d\). When \(d\le n/8\), the simple interpolant allows at most three rich heads and if three occur they account for every label.

## The last outside label

At least two heads are rich, since \(e\ge m\). If exactly two are rich, each population is at least \(e+2-4n/1000>1+e/2\) and thus both cores have at least \(t-1\) sites. Exactly one witness off both heads suffices. Apply the occupancy estimate to **all selected points on each head**, including points assigned elsewhere. The union contains at most \(2e+2\) of the \(2e+3\) selected labels, leaving at least one outsider. The following observation also applies when three heads occur.

For two heads of core sizes \(c_1,c_2\) with intersection size \(h\), any selected point off both has at most \(d\) hits on each core by polynomial uniqueness. Thus
\[
 t\le n-c_1-c_2+h+2d.
\]
In particular if both cores have at least \(t-1\) sites, then \(h\ge3t-n-2-2d\ge d\). Hence \(h=d\), and the head difference has constant direction after canceling the common roots. On the union of the cores there is at most one distinct fresh scalar for the two heads combined. Outside their cores there are at most \(n-2t+2+d\le e-m+1\) sites. Their total assigned population therefore satisfies
\[
 L_1+L_2\le2(e-m+1)+1\le e+2,
\]
since \(e\le2m-d\) and \(d\ge1\). This counts the exceptional label once, since assignments are disjoint. In particular at \(k=2\) we have \(d=1\) and \(e\le2m-1\), so even the extreme equality \(2(e-m+1)+1=e+2\) is allowed. For exactly two rich heads this contradicts the overrun even with the \(4n/1000\) residual allowance.

Suppose now all labels are assigned to three rich heads. Each pair has an outside point because the third head has more than two distinct labels, and meets each of the others in at most one scalar. Call a head full when \(c\ge t-1\). If two heads are full, the preceding inequality forces the third to have at least \(e+1\) labels, hence to be full as well. Applying that inequality to every pair gives total population at most \(3(e+2)/2<2e+3\).

If no head is full, each population is at most \(1+\lfloor e/2\rfloor\), again insufficient. With exactly one full head the only possible overrun has \(e\) even and populations \(e+1,e/2+1,e/2+1\). The core sizes are necessarily \(t-1,t-2,t-2\). Compare the full head and a deficient one. The same outside-point inequality gives \(h\ge d-1\). If \(h=d-1\), the common direction after cancellation has degree at most one. For a nonconstant direction every deficient label needs an outside site, since two fresh hits are required and at most one can occur on the opposite core. The outside supply is at most \(n-2t+3+d-1\le e-m+1\le e/2\), using even \(e\le2m-1\). For a constant direction, including the case \(h=d\), all but at most one deficient label need two outside sites each. Their supply is at most \(e-m+2<e\). Both cases contradict occupancy \(e/2+1\).

## Attainment

The [two-head construction](three-rates-two-head-window.md#cover-and-attainment) applies from \(E\) through \(J+1\). Indeed the needed common locator degree \(\max(0,2(t-1)-n)\) is at most \(k-2\), and even at \(J+1\) one has \(t-1\ge k\). The field size exceeds \(3n\), enough to prescribe two fresh directions per unused site and keep all labels finite. This gives the claimed mass and the first-failure formula by comparing the attacked count with its predecessor.

## Smooth fields at production length

Let \(n=2^{30}\), \(q=p^s\) with \(n\mid q-1\), and \(B=\lfloor q/2^{128}\rfloor\) in the stated interval. Since \(2E+2>2n/3\) and \(2J+4<2n\), we have \(2^{159}/3<q<2^{159}\). The [uniform characteristic lemma](uniform-two-head-threshold.md) yields \(p\ge n-1\). If \(p\le3n\), then
\[
 (3n)^4<2^{159}/3,\qquad (n-1)^6>2^{159},
\]
so \(s=5\). The order of \(p\) modulo \(n\) divides both five and \(2^{29}\), hence \(p\equiv1\pmod n\). This implies \(p\le2n+1\), contradicting \((2n+1)^5<2^{159}/3\). Thus \(p>3n\), as needed.
