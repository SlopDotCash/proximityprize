# A two-locator test and restrictions at the smaller rates

Use the [second budget assumptions](margin-one-second.md). Here \(B\) denotes the second private part, and the budget is \(2e+3\). A finite test below decides whether this budget first fails at \(e\) or at \(e+1\). It uses grid supports, polynomial divisibilities, evaluations and projective point counts. It requires no received-word search. It can still be prohibitively large.

## Test

Partition the grid into \(A,B,C,E\) of respective sizes \(m+1,m+1,d-1,u\), where \(u=m+1-d\). Write \(D=L_C\) for the monic locator. Use the following polynomials for the test.
\[
 (P,Q)=(L_S,\lambda L_T),\quad
 S\subseteq A,\ T\subseteq B,\quad |S|=|T|=d,\quad D\mid P-Q.
\]
The nonzero multiplier \(\lambda\) is fixed by evaluation at any one site of \(C\). Attach to the pair the nonzero affine polynomial \(U=(P-Q)/D\). Choose two list entries indexed by \(0,1\) with \(U_0,U_1\) linearly independent. Put
\[
  \mathbf P=(P_0,P_1),\quad \mathbf Q=(Q_0,Q_1),\quad \mathbf U=(U_0,U_1).
\]
For a nonzero vector \(w\) let \(K(w)\in\mathbb P^1(F)\) be its kernel direction, namely the unique projective point represented by \(v\ne0\) with \(w\cdot v=0\).

1. Form the set \(M\) of all \(K(\mathbf U(x))\) for \(x\in A\cup B\) together with all \(K(\mathbf P(x)), K(\mathbf Q(x))\) for \(x\in E\). These vectors are nonzero by independence and the root sets. There are \(2e+2\) entries before repetitions.
2. For every list entry \((P,Q,U)\), write \(U=\mathbf U\cdot v\) uniquely. Include \([v]\) in \(T_*\) exactly when
\[
 L_E\mid P-\mathbf P\cdot v.
\]
The same condition with \(Q\) holds automatically. The two basis entries always pass.
3. Test \(|M\cup T_*|\ge 2e+4\). The budget first fails at \(e\) if some choice passes. Otherwise it first fails at \(e+1\).

When building the list one can first choose \(C\) and the four private supports of the two entries. Their unions on each side must have size at most \(m+1\), with opposite sides disjoint. All remaining choices concern grid sites.

## Proof of the test

Necessity follows from the [two-outsider argument](margin-one-second.md). Use the two chosen outsider directions as a basis of the scalar plane, rescaling each vector so its first locator is monic. The first head is zero after translation. The second head and the received pair on the exterior now have coordinates \(D\mathbf U\) and \(\mathbf P\), respectively, since each basis outsider hits every exterior site. Every selected label on a head needs a fresh hit, placing it in \(M\). Every selected outsider's two locators, after a common rescaling, are a list entry satisfying the exterior condition.

Conversely take received pairs zero on \(A\cup C\), \(D\mathbf U\) on \(B\), and \(\mathbf P\) on \(E\). The two heads provide nonjoint witnesses at all directions in \(M\), since the \(t-1\) defining sites pin both polynomials and the fresh hit is outside the joint core. Each passing list entry gives \(t\) hits at \(S\cup T\cup E\). Any joint pair on these sites would be a constant vector times \(P\) because it vanishes on \(S\). On \(T\) it would equal \(D\mathbf U\), so both affine components of \(\mathbf U\) would be proportional to \(U\) at the \(d\ge2\) sites of \(T\), and hence as polynomials. This is impossible.

Select any \(2e+4\) directions in the union and choose the point at infinity outside them, possible since \(q>4n\). A change of basis in the received pair preserves joint explanation in both directions. Individual nonzero rescaling of a scalar combination rescales its witness without changing its hits. Thus all these directions give ordinary finite bad scalars. The predecessor upper bound and the attack at \(e+1\) are in [the margin-one proof](margin-one.md).

## When the exterior determines every outsider

Assume \(u>d\), including rates one eighth and one sixteenth. The test is then simpler since \(P=\mathbf P\cdot v\) follows from agreement on \(E\), and similarly for \(Q\). All outsiders lie on the same third polynomial head. Count directions \([v]\) such that both combinations have degree \(d\) and split with distinct roots in the corresponding private sets. This gives exactly \(T_*\).

Write \(r=|T_*|\). Put \(G_A=\gcd(P_0,P_1)\), \(G_B=\gcd(Q_0,Q_1)\) and let
\[
 a=d-\deg G_A,\quad b=d-\deg G_B,\qquad
 f=K(\mathbf P/G_A),\quad g=K(\mathbf Q/G_B).
\]
These are everywhere defined on the finite grid. For each passing direction its private roots on the first side consist of the fixed roots of \(G_A\) and a disjoint fiber of \(a\) points. Indeed a root shared with \(G_A\) after division would give a multiple root of the original combination. The analogous statement holds on the second side. If \(a=0\) or \(b=0\), the corresponding map is constant and has empty fibers at the passing directions. Consequently
\[
 (r-1)a\le u,\qquad (r-1)b\le u.
\]
The nonzero cross determinant \(P_0Q_1-P_1Q_0\) vanishes on \(C\) and is divisible by \(G_AG_B\). Its reduced degree is at most \(a+b\), so
\[
 a+b=d-1+\ell,\qquad \ell\ge0,\qquad
 r\le 1+\left\lfloor\frac{2u}{d-1}\right\rfloor
   =\left\lfloor\frac{e}{d-1}\right\rfloor.
\]
In particular \(r\le4\) at rate one eighth and \(r\le9\) at rate one sixteenth. If the test passes, the total number of repetitions among all entries (including \(T_*\)) is at most \(r-2\). Thus at one eighth at most two collisions are affordable, and at one sixteenth at most seven. The maps \(f,g\) give the exterior entries of \(M\).

## Excluding common symmetries at large outsider populations

Suppose a nonidentity Möbius transformation permutes the grid and preserves both \(f\) and \(g\) there. Its orbits have at least two sites except at at most two fixed points. The \(r(a+b)\) private moving roots described above form a union of whole orbits, since the passing fibers are complete on the grid. None of these orbits meets \(C\) or \(E\). On \(C\) the two maps agree. They agree at at most \(\ell\) further sites by the reduced determinant bound. The orbits of \(C\) thus contain at most \(\ell\) exterior sites. Remove those sites from \(E\) and choose one representative per distinct \(f\) value on the remainder. This gives at least \(u-\ell-(r-2)\) distinct orbits. Hence
\[
 n\ge d-1+r(d-1+\ell)+2(u-\ell-r+2)-2
    \ge (r+1)(d-1)+2u-2r+2.
\]
Substitution excludes any such common symmetry when \(r=4\) at rate one eighth or \(r\ge7\) at rate one sixteenth. Indeed the right side at the minimum respective populations exceeds \(n\) by \((n-320)/24\) and \((n-608)/24\), respectively, and is increasing in \(r\). In particular common factorization through \(X^2\) on a dyadic multiplicative grid is impossible in these cases. This does not exclude arbitrary reduced maps or decide whether the test can pass at these two rates.
