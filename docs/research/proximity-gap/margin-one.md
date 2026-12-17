# The margin-one boundary and three split locators

Let \(n=3m+2\ge 2^{30}\), \(1\le d\le m\), \(k=d+1\), \(t=m+d+1\) and \(e=n-t=2m+1-d\). Fix an injective grid in a finite field of size \(q>4n\). For the upper bounds assume characteristic \(p>4n\). The constructions only need the size hypothesis.

Call the following the locator condition. On the grid choose pairwise disjoint sets \(A_0,B_0,C\) of sizes \(d,d,d-1\). There must be nonzero polynomials \(P,Q\), each a scalar times the monic locator of \(A_0,B_0\) respectively, with
\[
   D\mid P-Q,\qquad D=\prod_{x\in C}(X-x).
\]
Thus the ratio of the two monic locators has to be constant on \(C\).

* For \(d\ge5\), more than \(2(e+1)\) bad labels are possible **if and only if** the locator condition holds.
* For every \(d\) it suffices. It holds on all grids when \(d=1,2\), and on every multiplicative coset grid when \(d\mid n\).
* For \(d=1\) the exact maximum on a multiplicative coset grid is \(5m+3\).

These are written results on the scalar bad count. The probabilities are given by division by \(q\) and apply at every positive width.

The [Lean arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/MarginOneAccounting.lean)
derives the tight pair from the two- or three-head incidence inequalities.
It also proves the degree-one upper count for three heads given the
incidence and union inequalities. The extraction, polynomial realizations
and passage to operational boundaries here are written arguments.

## Construction

Write \(U=(P-Q)/D\), a nonzero affine polynomial, possibly constant. Choose an affine polynomial \(V\) independent of \(U\), nonvanishing on the grid. One can take \(V=1\) when \(U\) is nonconstant, and otherwise \(V=X-r\) for any off-grid \(r\). Enlarge \(A_0,B_0\) to disjoint private sets \(A,B\) of size \(m+1\) each, avoiding \(C\). The remaining exterior set \(E\) has size \(m+1-d\). Use the polynomial pairs
\[
 H_1=(0,0),\qquad H_2=(DU,DV).
\]
Use the first pair as received values on \(A\), the second on \(B\), and their common zero pair on \(C\). At each private site \(x\) the opposite head gives a fresh label \(-U(x)/V(x)\), distinct across the private sites by affine independence. We need these labels to avoid zero, the intended outsider. If \(U\) vanishes at a grid point outside \(C\), it is necessarily outside \(A_0\cup B_0\) by disjointness, and we reserve it for \(E\) when enlarging the sets. This is possible since \(|E|\ge1\).

On \(E\) choose received values \((P(x),v_x)\). The two fresh labels are
\[
 -P(x)/v_x,\qquad -Q(x)/(v_x-D(x)V(x)).
\]
They are nonzero when finite. Each specified earlier label excludes at most one slope per expression. Avoid two poles and at most one equality of these expressions, since \(P(x)D(x)V(x)\ne0\). Even the crude bound \(4(e+1)+3<4n\) suffices for all exclusions. Thus there are \(2(e+1)\) distinct nonzero head labels. Each has its \(m+d=t-1\) defining sites and one fresh agreement. Since \(t-1\ge k\), the defining sites pin both polynomials of the pair, so the fresh site guarantees nonjointness.

At label zero the polynomial \(P\) hits \(A_0\cup B_0\cup E\), exactly \(2d+(m+1-d)=t\) sites. A joint explanation of the second received word there would have to be a scalar multiple of \(P\), since it vanishes on \(A_0\). On \(B_0\) we have \(P=DU\), so when \(d\ge2\) this would make \(V\) proportional to \(U\) at two distinct points and hence identically, impossible. When \(d=1\), reserve the first exterior site to avoid the single slope prescribed by the unique degree-one interpolant on \(A_0\cup B_0\). There is room since \(4(e+1)+4<4n\). Thus zero is a bad label as well.

For \(d=1\) the locator condition is empty. For \(d=2\) choose the ratio of the two multipliers by evaluation at the one point of \(C\). On a multiplicative coset grid when \(d\mid n\), take three complete \(d\)-cosets with respective monic locators \(X^d-a,X^d-b,X^d-c\). Choose \(\lambda=(a-c)/(b-c)\), so \(P=X^d-a\), \(Q=\lambda(X^d-b)\) give \(P-Q=(1-\lambda)(X^d-c)\). Use all but one point \(\gamma\) of the third coset as \(C\), reserving \(\gamma\) for \(E\).

## Necessity when d is at least five

Use the extraction in [the margin-two argument](saturated-all-dimensions.md) on \(2e+3\) selected labels. The simple cubic surplus becomes \(8m+22-20d>0\) for \(d\le n/8\). For \(d>n/8\) the double quartic surplus becomes \(10d-25>0\). The uniform estimates still hold since the same \(m,d\) give the same weight bound and \(A\le12m<4n\). The gap \(t^2-nd\ge n^2/12\) follows from \(t^2-nd=(d-m/2)^2+3m^2/4+2m+1\). For three rich collinear heads, at most 2999 sites are uncovered at the first count and the second count requires \(3(t-d)=n+1\) sites, still impossible. Noncollinear triples are excluded for \(d>n/8\) by the same determinant bound. Thus there are either two rich heads with residual at most \(4n/1000\), or three rich heads accounting for every label.

Call a core full if it has at least \(t-1\) sites. In the two-head case both are full by population. In the three-head case, if there are fewer than two full cores, the only possible overrun has populations \(e+1,e/2+1,e/2+1\) and cores \(t-1,t-2,t-2\). Their sum \(3t-5=n+3d-4\) exceeds the determinant bound \(n+2d\) when \(d\ge5\).

Choose two full cores and any selected point off both, which exists by the two whole-head caps. As before their overlap has size \(h\ge d-1\). If \(h=d\), the constant direction bounds their total assigned population by
\[
  2(n-2t+2+d)+1=2(e-m+1)+1=e+4-d\le e-1,
\]
insufficient even with a third head or the residual allowance. Hence \(h=d-1\). All inequalities in the exterior bound are equalities:
\[
 t\le |E|+2d\le n-2(t-1)+(d-1)+2d=t.
\]
Both core sizes are \(t-1\), each private set has size \(m+1\), and the outsider must hit the entire exterior and exactly \(d\) private sites per side, with no shared hit. Subtract each head at the outsider scalar from the outsider polynomial. The resulting two nonzero degree-at-most-\(d\) polynomials vanish on the two disjoint \(d\)-sets and coincide on the overlap. This is the locator condition.

If the condition fails, the ordinary two-head lower bound still gives \(2(e+1)\), since the common locator degree \(\max(0,2(t-1)-n)\le k-2\) and \(t-1\ge k\). The same construction is available at \(e+1\), as \(t-2\ge k\). At \(e-1\), the margin is four and the same extraction has larger agreement, ruling out any outsider to two full heads. Hence the two budgets \(2e+2,2e+3\) both have first failure \(e+1\) if the condition fails. When it holds, the first of these budgets has first failure \(e\). The [intersection bound for two outsiders](margin-one-second.md) settles
the second budget whenever \(3d>2m+3\), in particular at quarter rate.
At smaller degrees a single outsider leaves the second budget open.

## Exact count in dimension two

Here \(d=1\), \(e=2m\), \(t=m+2\). To exceed \(5m+3\) one must have three rich heads in the simple cubic extraction, each with at least \(m+2\) assigned labels since each has at most \(2m+1\). Each core has at least \(m+1\) sites. If two cores meet in a point, they have constant direction and at most \(m+1\) exterior sites, giving pair population at most \(2m+3\), impossible. Three disjoint cores need at least \(3m+3>n\) sites.

For equality let the grid be a coset of a cyclic group with generator \(\eta\). Partition its consecutive points into \(m\) blocks of three marked \(A,B,E\), then a pair marked \(A,B\). Thus \(B=\eta A\) and \(A,E,\eta^{-1}E\) are disjoint. Choose \(\lambda\) outside the subgroup in the multiplicative group of the field, and solve
\[
  c/b=\lambda,\qquad (c-1)/(b-1)=\lambda/\eta.
\]
Indeed \(b=(\eta-\lambda)/(\lambda(\eta-1))\) and \(c=\lambda b\), both outside \(\{0,1\}\). Use received pairs \((0,0),(X,1),(cX,b)\) on \(A,B,E\), respectively. The first two heads give labels \(-(A\cup B)\) on each other's cores, and \(-\lambda E,-\lambda\eta^{-1}E\) on the exterior. Each has \(m+1\) defining sites. The third head has \(m\ge2\) defining sites and labels \(-\lambda A\), each hitting \(x\in A\) and \(\eta x\in B\). All fresh hits are nonjoint by uniqueness on the defining sites. The unscaled and scaled classes are disjoint by the choice of \(\lambda\), giving \(2(m+1)+2m+(m+1)=5m+3\) distinct labels.

## Smooth fields at odd dyadic exponents

The characteristic condition for the upper bounds is automatic on smooth grids at the two disputed budgets, after the following refinement. Let \(n=2^\nu\), \(\nu\ge31\) odd, \(q=p^s\), \(n\mid q-1\), and
\[
 B=\lfloor q/2^{128}\rfloor\in\{2e+2,2e+3\}.
\]
In particular \(q>4n\). When \(d\le n/8\), simple interpolation only needs \(p>4m\) as in the [dyadic supplement](saturated-dyadic-supplement.md). When \(d>n/8\), the same double vertical factor proof as in that supplement works with \(p\ge2n-1\). In detail the quadratic bound is \(6m\), and the sole cubic or quartic bound is \(12m-2n\). In the mixed cubic case the identity-site count is at most \(e+d+\Delta=2m+1+\Delta\), leaving at least \(m+1-\Delta\) double vertical sites and giving \(\deg_X H\le6m-2d-2-2\Delta\). All these bounds are less than \(2n-1\). The same proof applies at the predecessor \(e-1\), by retaining the interpolation parameters and using the stronger actual agreement.

We have \(2/3<q/2^{\nu+128}<11/8\) from the budget. As in the [even-exponent check](saturated-dyadic-supplement.md#characteristic-check-for-even-exponents), the uniform characteristic lemma gives \(p\ge n-1\). Suppose \(p<2n-1\). Again \(2\le s\le5\) and \(0\le128-(s-1)\nu\le s\). The odd-exponent possibilities are \((s,\nu)=(2,127),(3,63),(5,31)\). For odd \(s\) we have \(p=n+1\), impossible since \(3\mid2^\nu+1\). When \(s=2\), the order condition gives \(p\equiv\pm1\pmod{n/2}\) and \((p/n)^2>4/3\). Thus \(p=3n/2\pm1\), and \(q/2^{\nu+128}>11/10\). Comparing with \(B\le4m+5-2d\) gives \(d<n/8\), where the simple threshold \(p>4m\) holds. In fact neither candidate has either budget at any of the three prize rates, since their ratios are within \(2^{-120}\) of \(9/8\), whereas the three budget windows are within \(2^{-120}\) of \(5/6,13/12,29/24\) respectively at this exponent.

[Exact parameter and small-field checks](../../../scripts/probes/probe_margin_one.py) enumerate the characteristic alternatives and test the dimension-two construction at nine lengths from eight through 32. For each field and each scalar the script groups site pairs by their affine interpolant. A polynomial with \(r\) hits occurs exactly \(\binom r2\) times. The corresponding hits are jointly explained if and only if every pair in that group yields the same two received-coordinate interpolants. The computed bad-label set coincides with the predicted one in each instance. These checks concern the construction and do not replace the large-length upper bound.
