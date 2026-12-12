# Puncture transfer and the cost of an extra root

The [scalar transfer](../../../ArkLib/Research/ProximityGap/Frontier/Puncture.lean) and [budget inequalities](../../../ArkLib/Research/ProximityGap/Frontier/PunctureBudget.lean) are in Lean. The refinements below have written proofs. Run `python3 scripts/probes/probe_puncture_transfer.py` for the exact inequalities and small-field regression tests. The sponsor specialization uses the existing half-rate four-site and lower-rate padded DEEP failure bounds. The arbitrary-domain version uses no subgroup assumption.

## Operational conclusion

Put \(P=2^{128}\), \(P\le q<P^2\), \(B=\lfloor q/P\rfloor\). Take \(n=2^{30}\), dimension \(k\) as in the table and any injective evaluation domain \(D\) over \(\mathbb F_q\). Suppose the worst-case number of bad MCA scalars for dimension \(k\) at integer error count \(e\) is at most \(B\). Then at **every** center the closed lists below have size at most

\[
 B+\lceil cB/P\rceil-1.
\]

* Use dimension \(k\) on **any single deletion** of \(D\), still allowing \(e\) errors. This also bounds the original unpunctured list with the same error count.
* Alternatively use dimension \(k+1\) on all of \(D\), allowing \(e\) errors.

The width of either list and the MCA width may be arbitrary positive integers. The statement compares integer error counts. On a puncture the relative radius is \(e/(n-1)\).

| rate | arbitrary D, either list | sponsor smooth D, deletion | sponsor smooth D, higher dimension | smooth first excluded error used |
|---|---:|---:|---:|---:|
| 1/2 | 134217728 | 125698046 | 125698046 | 520093693 |
| 1/4 | 100663296 | 97443840 | 97443841 | 792723457 |
| 1/8 | 58720256 | 57073664 | 57073665 | 926941185 |
| 1/16 | 31457280 | 31045632 | 31045633 | 1000341505 |

In particular when \(c B\le P\), all these lists are safe at the exact budget. This includes \(q\le2^{229}\) uniformly. Equivalently the first MCA failure occurs at or before the first list failure in either of those comparison problems in this range. The older same-domain projective estimate uses \(B^2(k-1)<q+1\). Two savings here come from counting unordered pairs and debiting their unavoidable collisions inside the domain. For larger fields the displayed extra allowance need not vanish. This result alone does not order the two thresholds there.

## Proof of transfer

Write \(t=n-e>k\). Use \(h\in\{0,1\}\) deleted coordinates \(A\), \(m=n-h\), \(d=k+1-h\), \(u=t-h\), \(H=\prod_{a\in A}(X-a)\). Take any \(R\) distinct scalar polynomials of degree below \(d\), each with \(u\) marked agreements with a common word \(y\) on \(D\setminus A\). Extend \(y\) arbitrarily over \(A\). For every one of the \(N=q+1-m\) projective points outside the punctured domain we can realize the negatives of the corresponding evaluations as bad scalars of one pair of received words.

1. At finite \(z\notin D\) use \(U=Hy/(X-z)\), \(V=H/(X-z)\). The folded polynomial for \(-f(z)\) is \(H(f-f(z))/(X-z)\), of degree below \(k\). It matches on the marks and on \(A\). A representative \(b\) of degree below \(k\) for \(V\) there would give \((X-z)b-H\) of degree at most \(k\) with \(t>k\) roots but nonzero value at \(z\).
2. At infinity use \(U=Hy\), \(V=HX^{d-1}\) and subtract the top coefficient of \(f\) times \(V\) from \(Hf\). The result has degree below \(k\), whereas \(V\) is monic of degree \(k\).
3. When \(A=\{z\}\), use \(U=y\) off \(z\), \(U(z)=0\), \(V=-1_{\{z\}}\). The folded polynomial is \(f\). A representative of \(V\) would have at least \(k\) zeros and a nonzero value at \(z\).

For a fixed projective point, loss in the number of distinct labels is at most the number of colliding unordered pairs. A pair collides at most \(d-1\) times on the projective line, including each shared marked site. If \(Ru=bm+r\), \(0\le r<m\), then by balancing the mark counts the number of shared marks summed over pairs is at least \(J=(m-r)\binom b2+r\binom{b+1}2\). Consequently some pair of words has at least

\[
 R-\left\lfloor C/N\right\rfloor,\qquad
 C=(d-1)\binom R2-J
 \le \tfrac12(d-1-u^2/m)R^2+\tfrac12(u-d+1)R
\]

bad labels. The last inequality follows by Cauchy–Schwarz on the mark counts. In particular \(C<(R-B)N\) suffices.

For interleaved lists select the required \(R\) tuples first. Each pair forbids a proper linear subspace of projections to a scalar polynomial, since the tuple difference is nonzero. When \(\binom R2<q\), one projection separates all chosen tuples and preserves their marked agreements. A scalar MCA witness lifts by repeating the same pair across all rows. Any joint explanation would restrict to a scalar explanation.

## Exact threshold arithmetic

For arbitrary domains use \(t_0=k+1\). In the smooth columns take \(t_0=n-e_{\rm excluded}+1\) from the last column, by the previous failure constructions and monotonicity. For \(t\ge t_0\) set

\[
 \alpha=\tfrac12(d-1-(t_0-h)^2/(n-h)),\qquad
 c=1+\lfloor\alpha\rfloor,\quad a=\lceil cB/P\rceil,\quad R=B+a.
\]

The checker verifies each table entry and

\[
 0<\alpha<c\le n/8,\qquad
 \alpha(P/c+2c+c^2)+n(1+c)/2<P-n,\qquad P+2c+c^2<2P.
\]

Since \(1\le a\le c\), we have \(R^2/B\le B+2c+c^2<2P\), so projection is available. Also \(B\le aP/c\) and \(R/B\le1+c\), giving
\[
 C/B\le\alpha(B+2c+c^2)+n(1+c)/2<a(P-n)\le aN/B.
\]
This rules out a safe MCA point with \(R\) list members. To cover \(t\le k\) on arbitrary domains, already at \(t=k+1\) take \(h=1\) and center \(X^k\) on the puncture. For each \(k\)-subset \(S\) the polynomial \(X^k-\prod_{s\in S}(X-s)\) qualifies. There are at least \(\binom{256}{128}>P+n\) distinct choices by fixing \(k-128\) sites and choosing 128 among another 256. The bound just proved gives failure there, hence at every lower agreement threshold.

## Extra information at a fixed center

Let \(L_j(y)\) count distinct degree-below-\(k\) tuples with at least \(j\) hits at the original center. Every \(t\)-hit tuple survives every deletion at threshold \(t-1\). Every tuple with exactly \(t-1\) hits survives at \(n-t+1\) deletions. Averaging the punctured lists therefore gives, at a safe MCA point,

\[
 L_t(y)+\left\lceil\frac{n-t+1}{n}\big(L_{t-1}(y)-L_t(y)\big)\right\rceil
 \le B+\lceil cB/P\rceil-1.
\]

If an ordinary list already exceeds \(B\), two distinct tuples force \(2t-n\le k-1\) by their common hits. The adjacent shell then contains at most
\(\lfloor n(\lceil cB/P\rceil-2)/(n-\lfloor(n+k-1)/2\rfloor+1)\rfloor\)
members. A negative upper bound means simultaneous safety and list failure are impossible.

## Relation to the Lean bound

The checked core in `Puncture.lean` uses only finite external points, so the three projective cases above are unnecessary for the operational conclusion. In `Puncture.room` the argument called `d` is the maximal source degree \(d-1\) in the notation here. The criterion at \(R=B+a\) rearranges to
\[
 \tfrac12\big(d-1-u^2/m\big)R^2 + \tfrac12(m-(d-1))R < a(q-n).
\]
The same threshold arithmetic proves this slightly weaker sufficient condition since the linear term is bounded by \(nR/2\) and \(B(P-n)\le q-n\). The core uses a polynomial multiplier \(H\) vanishing on every deleted site and nonzero outside the domain. It calls the existing quotient theorem on \(Hf\) with label \(-H(z)f(z)\) and center \(Hy\). Multiplication by the nonzero \(H(z)\) preserves distinct labels. The witnesses differ from the projective construction above but give the same bad counts on finite external points.

For the counting step the Lean proof sums energies, the number of ordered pairs including the diagonal having equal values. On external sites an image of size at most \(B\) forces energy at least \(3R-2B\), because each positive integer fibre size \(x\) satisfies \(x^2+2\ge3x\). On retained sites the summed energy is at least \((Ru)^2/m\) by Cauchy–Schwarz on the counts of hits to the center. The upper bound on total energy is \(R(q-n+m)+R(R-1)(d-1)\), from the diagonal and the polynomial root bound. The displayed criterion contradicts those simultaneous bounds.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PunctureSecurity.lean)
also verifies the interleaving step and the uniform numerical bound for
$0<k$, $k+e<n\le2^{30}$, $2^{128}\le q<2^{256}$. On the original
grid or after any single deletion, the transferred budget is
$B+\lceil B/2^{101}\rceil-1$. The theorem `grid_transfer` uses the exact
prize radii and the original budget for $q\le2^{229}$. The comparison in
dimension $k+1$, removal of the near-capacity boundary hypothesis, sharper
rate-specific constants and exact projective count are written deductions.

## Boundary and domain details

Error counts are integers in \([0,n]\). The safe-point assertion implies \(t>k\) before using a radius on a deletion, so \(0\le e<n-1\) automatically. If \(q<P\) and the evaluation domain exists, the exact target budget is zero. The received pair \((0,X^k)\) already has bad scalar zero at zero errors since \(k<n\). Thus there is no safe MCA point in that range. For the arbitrary-domain proof alone \(q=P^2\) is also admissible, since all uses of \(B\le P\) are weak. The smooth columns invoke bounds whose stated upper field limit is strict. The smooth hypothesis means `ReedSolomon.Smooth D`. The lower-rate Lean endpoints use an index of type `Fin (2^30)`. A bijection of the coordinate index sets transports the evaluation map, agreement sets and witnesses and preserves their sizes. No smoothness property is needed for the punctured domain. No characteristic or primality condition enters the elementary counting or interpolation steps.

For the interleaving comparison, the chosen vector polynomials are distinct as coefficient tuples and restrictions to the puncture remain injective because \(n-1\ge k\). A nonzero tuple difference has a nonzero coefficient vector, so annihilating that tuple imposes at least one nontrivial linear equation on the projection coefficients. For width \(w\ge1\), at most \(\binom R2 q^{w-1}<q^w\) projections are forbidden. An adversarial center can be projected by the same coefficients. Repeating scalar rows for the MCA witness works at any positive target width, independently of the list width.

## Limits of the proof

[Fixed multipliers](fixed-multiplier-rigidity.md) explain the one-root
allowance in the full-span case. [Abstract evaluation tables](sparse-transfer-obstruction.md)
attain the predicted loss at large field sizes while preserving many
root tests. The construction lacks global Reed–Solomon interpolation.
It does not settle whether these codes allow same-budget transfer there.
