# Jet interpolation on a single fraction graph

Let \(F_n\) be the image of the two-cap space at caps \(nd,nw\) in
a commutative algebra \(A\) over \(K\). For an element \(t\in A\)
put \(G_n=\sum_{i=0}^n t^iF_{n-i}\). Suppose \(S\in F_1\),
\(tS\in F_2\), and multiplication by \(S\) is injective on \(A\).
On the quadratic ladder work in the localization at the separant
\(S\), taking \(t=C_2R/S\). Taking \(t=0\) and \(S=1\) includes
the case of a linear last equation.

The [two-cut bound](section-boundary.md) uses this filtration with
the second cap parameter one above the weight of the first equation.
The [graph inequality](../../../ArkLib/Research/ProximityGap/Frontier/SectionFraction.lean)
and [interpolation theorem](../../../ArkLib/Research/ProximityGap/Frontier/SectionInterpolation.lean)
are finite linear algebra statements over an arbitrary field.

## A finite graph bound

The surjection
\[
 F_{n+2}\oplus G_{n+1}\longrightarrow G_{n+2},\qquad (u,v)\longmapsto u+tv
\]
has in its kernel an injective copy of \(F_n\) via
\(a\mapsto(-tSa,Sa)\). Writing \(f_n,g_n\) for the dimensions, this gives
\(g_{n+2}+f_n\le f_{n+2}+g_{n+1}\). Since \(g_1\le f_1+f_0\),
induction gives \(g_{n+1}\le f_{n+1}+f_n\). This argument works even
when the numerator is a zero divisor and does not require any Hilbert
polynomial or deformation of the denominator.

## Local hypothesis and interpolation

Suppose three common equations \(x,y,z\in G_k\) admit, at each target
\(i\in T\), a \(K\)-algebra map
\[
 p_i:A\longrightarrow K[[X,Y,Z]]
\]
taking them respectively to \(X,Y,Z\), with constant term equal to the
target evaluation. Suppose \(u\in F_1\) takes pairwise distinct values
\(u_i\) there. The polynomials
\[
 L_i=\prod_{j\ne i}(u-u_j)/(u_i-u_j)
\]
belong to \(G_{|T|}\) and have evaluations \(\delta_{ij}\). The elements
\(x^a y^b z^c L_i\), indexed by \(i\in T\) and \(a+b+c\le r\), all lie in
\(G_{kr+|T|}\). A nontrivial dependence would have a nonzero coefficient
of minimal total order, say for \(a,b,c,i\). Applying \(p_i\) and taking
the coefficient of \(X^aY^bZ^c\) kills all terms of higher order, all
other triples of the same order, and all other targets by the constant
terms of the separators. This contradicts the choice of coefficient.

Consequently
\[
 |T|r^3\le 6g_{kr+|T|}\le 12f_{kr+|T|+1}.
\]
For \(k=2^{29}+80\), multiplying by 108 and allowing 1728 in place
of 1296 gives precisely the lower bound consumed by the section
population comparison, with shift \(L=|T|+1\) and \(E=0\).

## Scope

The value coordinate works for distinct messages over the rational
function field because their zeroth Taylor coefficients are the
polynomials themselves. It remains to construct the three common
equations and the formal maps on the actual targets. Smooth transverse
isolated intersections are natural candidates. This argument alone does
not construct such charts for an arbitrary cofactor. The full estimate
also has to address nontransverse or invariant components and the
two-fraction graph used for cubic factors. The one-fraction estimate
cannot be iterated with the same constant for that graph.

## Returning to differential polynomials

The properness step and the prime step have different conclusions.
Write \(K=F(X)\), and move the distinguished polynomial variable into
the coefficients before extending from \(F[X]\) to \(K\). A factor
\(H\) of positive last degree cannot divide a nonzero denominator
because the latter has last degree zero. Thus divisibility of any image
polynomial by the image of \(H\) descends to the polynomial ring after
clearing denominators. Applying this to the product of the two cleared
numerators proves that the image of \(H\) remains prime. Injectivity on
coefficients preserves support, so the actual degrees in the leading
coefficient calculation are unchanged.

One sufficient chart condition at a target is a local algebra \(B_i\)
receiving the ambient ring and formally smooth over the parameter ring
\(K[X_0,X_1,X_2]\), with the variables mapped to the three common
equations. Their values must vanish at the chosen \(K\)-point. The
residue evaluation then lifts along the completion of the parameter
ring at the origin. Its identification with formal power series gives
the required branch. Smoothness of \(B_i\) over \(K\) alone would leave
open whether the three chosen equations form parameters.

For a cofactor test, the ambient ring must impose both \(H\) and the
cofactor. All targets in the test use one denominator, one cost-one
fraction, and one triple of graph equations of level at most
\(2^{29}+80\). One may change local rings independently at different
targets. A different triple at each target would not justify the
minimal-order coefficient argument, since the equations for one
target could have order zero at another. Computing the proper
section charge separately for many such triples would count their
ambient degree repeatedly.

[SectionPrime](../../../ArkLib/Research/ProximityGap/Frontier/SectionPrime.lean)
proves primality and weight transport. [SectionSmooth](../../../ArkLib/Research/ProximityGap/Frontier/SectionSmooth.lean)
constructs each branch from the formal smoothness hypothesis.
[SectionSmoothPopulation](../../../ArkLib/Research/ProximityGap/Frontier/SectionSmoothPopulation.lean)
combines that construction with the cubic coefficient comparison.
[SectionSource](../../../ArkLib/Research/ProximityGap/Frontier/SectionSource.lean)
states the remaining chart hypothesis on the differential polynomials
used by the [58-case comparison](extended-reduction.md). The newer
[68-case result](combined-722350.md) has additional height tests.
