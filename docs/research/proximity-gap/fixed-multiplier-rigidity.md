# Which fixed multipliers permit a single scalar?

This obstruction is for identities on every coordinate, including those where the center and polynomial disagree. It does not restrict arguments that use only support-specific identities. It allows the output polynomial and scalar label to depend arbitrarily on the input polynomial.

Let \(2\le d\le n\) and \(1\le k\le n-2\). On a set \(D\) of \(n\) distinct field elements, let a family of degree-below-\(d\) source polynomials affinely span their coefficient space. Suppose there are fixed vectors \(m,w,v\), distinct labels for at least two members, and for every member \(f\) a scalar \(\gamma_f\) with
\[
 m f+w+\gamma_f v\in RS_k(D),\qquad v\notin RS_k(D).
\]
Products here are coordinatewise. The transfer uses \(U=my+w\) and \(V=v\).

**Classification.** Labels are a nonconstant affine rescaling of evaluations at one projective point, where infinity reads coefficient \(d-1\). Apart from a multiplier supported on one point, the multiplier can vanish at at most \(k-d+1\) sites. When \(d>k+1\) only the one-point exception remains. In that exception any bad support of size greater than \(k\) forces the same single scalar.

To see this, let \(Z=\prod_{x\in D}(X-x)\). The rows \((x^r/Z'(x))_{x\in D}\), \(0\le r<n-k\), form a check matrix by interpolation and the Vandermonde rank. Subtract any one family member, apply this check matrix, and use affine spanning. The matrix on the source coefficients must have rank one, with column space spanned by the syndrome of \(v\). Its entries are \(S_{r+j}\), where
\[
 S_i=\sum_{x\in D}m(x)x^i/Z'(x),\qquad 0\le i<N=n-k+d-1.
\]
A nonzero rank-one Hankel rectangle with both dimensions at least two either has \(S_i=Cz^i\) or has just its last term nonzero. Indeed a first nonzero index strictly between the endpoints lies on an antidiagonal with two consecutive positions. The corresponding two-by-two determinant is the negative of a nonzero square. If \(S_0\ne0\), the first two rows are proportional and the first two columns are proportional, both by \(z=S_1/S_0\). The rank-one identity \(S_{r+j}S_0=S_rS_j\) gives all remaining entries. Its row space proves the label assertion.

When \(N\le n\), the kernel of the moment map consists of evaluations of polynomials of degree at most \(k-d\), by interpolation and rank, with negative degree meaning zero. For the three possible kinds of projective point, representatives up to nonzero scale are

* \(1/(x-z)\) off domain, by interpolating \(X^i\) at \(z\) to give moment \(-z^i/Z(z)\),
* \(1_{\{z\}}\) on domain,
* \(x^{k-d+1}\) at infinity, by extracting the coefficient of degree \(n-1\) in interpolation.

Adding the kernel polynomials gives the stated zero bound by clearing denominators or counting roots away from the exceptional site. If \(N>n\), the moments satisfy the monic recurrence of \(Z\) for each available block of length \(n+1\). The first block forces \(Z(z)=0\) for geometric moments and the last block rules out a terminal impulse. The first \(n\) moments determine the multiplier uniquely.

For a pure one-point multiplier, subtracting two different labels shows \(v\) equals a codeword plus a nonzero impulse at that point. The same holds for \(U\) with possibly zero impulse. On a support omitting the point both rows are jointly represented. On a support containing it and at least \(k\) other points the folded polynomial is determined by those other points, so the two impulses must cancel. There is only one such scalar.

## Full physical fibres

Suppose the physical domain consists of full size-\(b\) fibres of \(X^b\) above a quotient domain \(E\), with \(|E|\ge j+2\), \(j\ge1\). The source family affinely spans degree below \(j+1\) in \(Y=X^b\). Target dimension is \(jb\). Allow a completely arbitrary multiplier on the physical domain in the preceding identity.

Interpolate separately on each fibre, writing \(m=\sum_{r<b}X^r m_r(Y)\). The physical code becomes the direct sum of \(b\) quotient codes of dimension \(j\), by grouping monomials by residue. Stack their syndrome matrices. The whole stack has rank one by the same subtraction argument. Every active block must therefore use the same projective point, since the common row line determines that point uniquely. Inactive blocks vanish as multipliers because the moment kernel is zero for source dimension \(j+1\).

Consequently off-domain multipliers are \(H(X)/(X^b-z)\), and infinity multipliers are \(H(X)\), where \(0\ne H\) has degree below \(b\). At most \(b-1\) physical zeros are possible, exactly the degree allowance in padded DEEP. For on-domain labels the multiplier is supported in one fibre. As above \(U,V\) are each a codeword plus a vector on that fibre. On supports of size at least \(jb+b\), the outside positions force the folded polynomial. A bad support needs some position in the fibre with nonzero direction residual where the two residuals cancel. There are at most \(b\) possible scalars.

The quotient rank list bound by itself supplies neither affine spanning nor literal full-coordinate identities. A restricted affine span, or a construction that only enforces identities on marked supports, could bypass this obstruction.
