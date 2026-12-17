# Signed total-degree caps for quarter-rate list safety

Let
\[
 n=2^{30},\qquad k=2^{28},\qquad
 P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513.
\]
For every prime \(p\ge P_{\rm BLS}\), every injective map
\(\alpha:\{1,\ldots,n\}\to\mathbb F_p\), every positive integer
interleaving width \(s\), and every received word
\(y\in(\mathbb F_p^s)^n\), the number of polynomial vectors
\(f\in(\mathbb F_p[X]_{<k})^s\) satisfying
\[
 \#\{i:f(\alpha_i)=y_i\}\ge474080800
\]
is at most \(\lfloor p/2^{128}\rfloor\).
Thus **599,661,024 errors are safe**, and the first failing error
count, if it exists, is at least **599,661,025**. This improves the
[previous written floor](grade-refund-quarter.md) of 599,660,971
by **54 errors**. No subgroup or generic-position assumption is used.
There is no upper restriction on \(p\).

The result is a **written proof with an exact arithmetic certificate**.
The new finite-width inequality and signed summation rule are
kernel-checked. The geometric interpolation and list-counting chain
remain written. The exact first failure remains open.

## The new inequality

Use \(D=k-1\), \(A=474080800\), and
\(\gamma=A-D+4=205645349\). The notation and quotient construction
are those of [the stopped comparison](stopped-quotient.md) and
[the degree-interval comparison](priced-quarter.md#whole-degree-intervals).
A fixed primitive equation has total degree \(d\), derivative weight
\(w\), last-slot degree \(q\), and discounted degree \(\Delta\).
Put
\[
 X=\Delta+\gamma+w\ge dD+\gamma.
\]
Let the initial auxiliary caps be \((W,V,c)\), and suppose
\(d\ge d_-\). At division step \(j\), the positive tuple
\(\beta=(i,h,a,r)\) has length \(x=i+h+a+r\) and weight
\(p'=i+2h+3a+4r\). It satisfies
\[
 p'\le W-jw=:W_j,\qquad r\le c-jq=:c_j.
\]
The actual total-degree cap is at most \(V-jd_-=:V_j\).
Let \(L_j=L_0-j(X-w)\), and set
\[
 F_j=L_0+W+\gamma-1-jX.
\]
The exact loss for one total degree \(t\) in this tuple is
\[
 (L_j+\gamma-Dt+p')_+-(L_j-Dt+p')_+.
\]
It is between zero and \(\gamma\), and is zero unless
\(Dt\le L_j+\gamma-1+p'\le F_j\). Assume
\(F_j\ge DW_j\) and \(V_j\ge W_j\); hence every positive tuple
has \(x\le\min(F_j/D,V_j)\). Summing over its possible ordinate
powers gives the upper bound
\[
 \gamma\min\bigl(1+F_j/D-x,\ 1+V_j-x\bigr).                 \tag{1}
\]
This is just finite coefficient counting, in any characteristic.
The integer version, including both zero truncations, is
`coefficient_band_sum_le` in
[PrizeCurves.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeCurves.lean).

The prior degree-interval proof always chose the first term of (1).
Choose instead a **fixed** prefix \(1\le j\le H\) on which to use
the second term. Use the first term at all later steps through \(J\).
Write
\[
 C_j=\#\{(i,h,a,r)\in\mathbb N^4:
       i+2h+3a+4r\le W_j,\ r\le c_j\}.
\]
If \(\mathcal L_J\) is the prior affine width-loss upper bound,
the new upper bound is
\[
 \boxed{\mathcal L_J-\mathcal C_H},\qquad
 \mathcal C_H=\frac\gamma D\sum_{j=1}^{H}
       (F_j-DV_j)C_j.                                      \tag{2}
\]
Indeed the difference between the two choices in (1) is independent
of the tuple length. There is no double counting of monomials.
Formula (2) is valid even if some or all of its correction is
negative. The kernel-checked theorem `signed_cap_sum` records this
choice of one cap at each selected step.

Keeping the selected steps fixed is essential for this endpoint argument.
On a degree interval, \(L_0\) is
affine in \(X\), so (2) is affine too. Selecting the better cap
separately at each \(X\), then merely testing endpoints, would
require a new concavity proof. Likewise, clipping a negative
correction to zero would invalidate the argument used here.

## The critical interval

Retain all the support sizes, prices and stopping indices of
[the previous schedule](grade-refund-quarter.md). Translate every
listed degree-interval endpoint by \(A-474080854=-54\); the excess
allowances stay the same. Only the first interval with
\((w,q)=(13,1)\) uses (2). Its data are
\[
\begin{gathered}
 d\in[20,21],\quad
 X\in[5574354449,5649851919],\\
 (m,W,V,c)=(12000000,11550000,21193791,2050000),\\
 J=180000,\quad H=10000,\quad d_-=20,\\
 L_0=13100100A-92931(X-13),\quad
 M_g=13100100-92931g.
\end{gathered}
\]
The guards \(V_j\ge W_j\) through \(H\), and
\(F_j\ge DW_j\) through \(J\), are checked at their endpoints.
The interval also forces \(d\le20\), because
\(X<21D+\gamma\).

Let \(Z,P,U\) denote the source monomial count, total-degree sum
and derivative-weight sum. The signed source lower bound is
\(L_0Z-DP+U\). The terminal global upper bound is
\[
 T_J(X)=\sum_{\beta,\ t\ge x}
                 (L_0+W-JX-Dt)_+,
\]
where \(\beta\) has caps \(W-Jw,c-Jq\); dropping the total cap
and replacing its weight by the maximum only increases this bound.
The sufficient test is
\[
\begin{split}
0<&\min_{X\in\{X_0,X_1\}}
  [L_0Z-DP+U-\mathcal L_J+\mathcal C_H-T_J(X)]\\
 &+n\min_{0\le g\le d_++w}
  [R(M_g-Jg,W-Jw,V-Jd_*,c-Jq)-R(M_g,W,V,c)],                 \tag{3}
\end{split}
\]
with \(d_*=\min(d_+,\lfloor(X_1-\gamma)/D\rfloor)\).
Here \(R\) is the exact enlarged rank from
[triangular contact](triangular-contact.md#formula).
The terminal local support lies inside the actual one, which is
the correct direction for a rank **lower** bound. We use exact
ranks at every contact, rather than a quadratic upper bound and
supporting-line lower bounds. This is an evaluation of the existing
rank formula, not a new local-rank theorem.

The global expression in (3) is concave: all terms except
\(-T_J\) are affine, and \(T_J\) is a sum of positive parts of
affine functions. Endpoint testing therefore covers the whole
interval. The contact minimum bounds every site, including misses.
The signed quotient telescope then yields a proper auxiliary
for the entire regular population on the retained factor.

At this interval both endpoints minimize at contact 12. Dividing
by \(mZ\) and taking floors gives:

| Endpoint \(X\) | Without (2) | Signed correction | With (2) |
|---:|---:|---:|---:|
| 5,574,354,449 | −27 | 87 | 60 |
| 5,649,851,919 | 1,048 | −195 | 854 |

The floors in a row need not add, since they are rounded separately.
A negative entry only records that this sufficient comparison fails.
A nonnegative refund uniform over this entire interval cannot capture
this gain: at the right endpoint even the first step has
\(F_1-DV_1<0\). The signed correction trades some unused margin
at that endpoint for a positive comparison at the other endpoint.
No support size or population charge is increased.

## Completing the list count

The remaining chain is the established multiplicity-29 proof in
[grade-refund-quarter.md](grade-refund-quarter.md). The replay checks
its numerical hypotheses at the new \(A\), rather than assuming
that a positive comparison survives a change of agreement count.
In particular it rechecks:

* Primary support \((2365,2325,4146,401,11306)\), with strict
  cutoff \(2365A-28\gamma\), two independent primary equations,
  and positive projection margin **497316507397211747777**.
* Early and Middle comparisons, with minimum margins
  **8837820951751738481** and **31399897845257153194470**.
  The smallest normalized Late margin is **991**.
* All 29 contiguous degree intervals, the full-chain tails,
  the 49 actual grades and 37 contact orders of the retained
  degree-24 quadratic, the twelve trace quadratics, the six
  special linear cases and four smaller leading cubics.
* 88,008 primary cofactor guards, 364 shifted determinant checks,
  182 additional moment checks, and 670 terminal triples,
  including 71 special triples.

The main interval groups have the following minimum normalized floors.
The additional low-contact trace comparison has full and stopped floors
1,851 and 38,423. The graded quadratic minimum is 582, at grade 65
and contact 14.

| Weight, last degree | Total degrees | Full chain | Stopped intervals |
|---|---:|---:|---:|
| 11, 2 | 28–29 | 3,469 | 115,258 |
| 12, 1 | 25–26 | 6,436 | 14,364 |
| 12, 2 | 24–25 | 1,054 | 4,945 |
| 12, 3 | 18–23 | 4,953 | 8,769 |
| 13, 1 | 20–21 | 1,933 | 60 |
| 13, 2 | 12–21 | 4,283 | 36 |
| 13, 3 | 9–19 | 738 | 18,861 |
| 14, 1 | 14–15 | 2,234 | 208,495 |
| 14, 2 | 10–15 | 383 | 177,723 |
| 14, 3 | 8–13 | 1,067 | 102,549 |

The population accounting subtracts retained degrees before charging
previous deletions, exactly as in
[coupled incidence](coupled-incidence.md) and the previous schedule.
Taking the maximum over every terminal triple gives
\[
 C=154014021922540013016564247727168429737
   <154095187621958656428822154526901524485
   =\lfloor P_{\rm BLS}/2^{128}\rfloor.
\]
The maximum occurs at \((22,12,2)\); the reserve is
**81165699418643412257906799733094748**. Every earlier deletion,
singular population and trace alternative is included in this
count. The correction affects existence of an auxiliary, not its
degrees, so the established proper-intersection charges still apply.

Packing the \(s\) message coordinates as coefficients of a new
indeterminate preserves distinctness, degree below \(k\), and
joint agreement. The geometric arguments therefore give the same
finite cap for every positive width. Only distinctness of the grid
enters the root counts. The inherited characteristic guards are
rechecked by the primary/cofactor and trace routines. Their bounds
are checked below either the minimum budget or that budget times
\(2^{128}\), which is at most \(P_{\rm BLS}\).
Thus the conclusion applies to every centre on every injective grid.

## Verification and limits

From the repository root, run the standalone entry point without `-O`:

```sh
python3 -B scripts/probes/probe_pp26_curves.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeCurves.lean
```

The Python program uses integers and `Fraction`, the existing exact
Taylor-rank lattice counts, and partition generating functions.
Its 411 small direct tests enumerate the actual clipped coefficient
widths and include positive, zero and negative corrections. At both
production endpoints it independently compares the residue sum in
(2) with a literal sum over all 10,000 selected steps. The partition
series has denominator
\((1-z)(1-z^2)(1-z^3)(1-z^4)(1-z)\); its tuple count is a
quasipolynomial of degree four and period dividing twelve. Multiplying
by the affine step weight gives degree at most five, so the existing
finite-difference summation is exact, not extrapolation from data.

`--controls-only` runs those direct width tests without the production
replay. The production replay imports the prior support tables and
counting routines read-only. It makes no network requests and writes
no files. The Lean axiom reports for `coefficient_band_sum_le` and
`signed_cap_sum` contain only `propext`, `Classical.choice` and
`Quot.sound`; the numerical error conversion uses only `propext`.
No new assumptions or admissions are introduced.

The written claim uses the earlier interpolation, exact enlarged-rank
and proper-intersection arguments, not just the newly formalized
arithmetic lemmas. Those arguments and the production lattice
summation are **not kernel-checked by this file**. The checks are
computational evidence for the explicit arithmetic in that written
chain. No conjecture is used for the new bound.

For comparison with the supplied research lead, the actual PDF of
[arXiv:2609.05870](https://arxiv.org/abs/2609.05870), Theorem 1.1,
states a bound \(n^{C_{\rm list}(\gamma,L)}\) above an effective
length threshold. Theorem 5.5 supplies a polynomial-degree jet cover
with another effective exponent. These quantified statements do not
by themselves give a list cap below the literal BLS budget at
\(n=2^{30}\); this note uses neither theorem as a numerical premise.
Generic-point plane-curve inequalities likewise do not supply the
all-centres, arbitrary-grid hypothesis needed here.

The remaining gap is substantial: the exact quarter-rate first
failure is still unknown, and this proof retains the prior
fourth-order interpolation and population costs. There is no new
failure witness, capacity theorem, or MCA conclusion.
