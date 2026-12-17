# Graded terminal ranks and a quarter-rate list bound

Let
\[
 n=2^{30},\quad k=2^{28},\quad D=k-1,\qquad
 P=52435875175126190479447740508185965837690552500527637822603658699938581184513.
\]
The certificate proves the following written bound: for every
prime \(p\ge P\), every injective evaluation grid of length \(n\) over
\(\mathbb F_p\), every positive interleaving width, and every received word,
at most \(\lfloor p/2^{128}\rfloor\) polynomial vectors of coordinate degree
less than \(k\) have at least **474,079,600 agreements**. Equivalently,
**599,662,224 errors are safe**, and the first failure is at least
**599,662,225**. The gain over the [previous signed-cap certificate](pp26-curves.md)
at 474,080,800 agreements is **1,200 errors**. There is no subgroup,
generic-position, or upper field-size hypothesis.

This is an incremental lower bound, not the exact threshold or a prize
solution. The geometric interpolation, triangular-rank equality and
intersection arguments remain written proofs. The new elementary counting
lemmas are kernel-checked. The production arithmetic is checked by the
standalone exact Python certificate linked below. No conjecture is an
input.

## A grade exclusion valid on a whole interval

Use the notation of [the stopped quotient](stopped-quotient.md),
[degree-interval comparisons](priced-quarter.md#whole-degree-intervals), and
[graded refunds](grade-refund-quarter.md). Write \(d,w,q\) for the total,
derivative-weight and last-slot degrees of a primitive factor, and put
\[
 \gamma=A-D+4,\qquad X=\Delta+\gamma+w\ge dD+\gamma.
\]
A positive tuple \((i,h,a,r)\) has length \(x=i+h+a+r\) and weight
\(u=i+2h+3a+4r\). The source support has caps
\[
 t\le V,\quad u\le W,\quad r\le c,\quad t+4x\le H.
\]
Let \(\mu\) be the actual \(t+4x\) degree of the factor. Division at step
\(j\) gives caps \(V-jd,W-jw,c-jq,H-j\mu\). For a retained total-degree
range \([d_-,d_+]\), every possible grade lies in
\[
 \max(d_-,5\lceil w/4\rceil)\le\mu\le d_++4w.             \tag{1}
\]
The lower bounds follow separately from a monomial attaining total degree
and one attaining derivative weight. The upper bound holds for every
monomial because \(x\le u\).

Consider a closed interval \(X\in[L,R]\), fixed marking constants \(C,b_0\)
with \(b_0\ge0\), and cutoff \(L_0(X)=CA-b_0(X-w)\). The old affine loss
charges each positive tuple at step \(j\) by
\[
 \gamma(1+F_j(X)/D-x),\qquad
 F_j(X)=L_0(X)+W+\gamma-1-jX.
\]
The existing guard \(F_j(X)\ge D(W-jw)\) makes this valid. Define
\[
 f_j=\left\lfloor\frac{L_0(R)+W+\gamma-1}{D}\right\rfloor
       -j\left\lceil\frac RD\right\rceil.
\]
Then \(Df_j\le F_j(X)\) throughout the interval. The integer powers
\(x\le t\le f_j\) satisfying \(t+4x>H-j\mu\) cannot contribute to the
actual coefficient loss. After reflecting \(y=f_j+1-t\), impose the
additional harmless cap \(y\le V\). Their exact number is
\[
 \rho_j(x,\mu)=
 \max\{0,\min(V,\ f_j-H+j\mu+4x,\ f_j+1-x)\}.           \tag{2}
\]
Thus a valid, interval-uniform refund is
\[
 \mathcal R_\mu=\gamma\sum_{j=1}^J
  \sum_{\substack{i+2h+3a+4r\le W-jw\\r\le c-jq}}
  \rho_j(i+h+a+r,\mu).                                  \tag{3}
\]
The loss bound is \(\mathcal L_J-\mathcal R_\mu\). The refund counts only
one exclusion per coefficient; it is not added to an overlapping
positive total-cap refund. Formula (2) also covers empty intervals and
negative residual grade bounds. The new Lean theorem
`excluded_coefficient_count` proves precisely this integer identity.
`refund_zero_coefficients` proves the finite-set subtraction rule.

## Opposite endpoints for the two grade-dependent terms

Let \(Z,P_1,U\) be the source monomial count, total-degree sum and weight
sum. Let \(R_0(g)\) be the enlarged source rank at order \(C-b_0g\).
With the terminal total cap omitted, put
\[
 T_\mu(X)=\sum_{\substack{u\le W-Jw,\ r\le c-Jq\\t+4x\le H-J\mu}}
             (L_0(X)+W-JX-Dt)_+.
\]
The global lower bound
\[
 G_\mu=\min_{X=L,R}
 \{L_0(X)Z-DP_1+U-\mathcal L_J+\mathcal R_\mu-T_\mu(X)\}   \tag{4}
\]
covers the entire interval: the expression is concave in \(X\).
It is nondecreasing in \(\mu\), since the refund increases and the terminal
global support shrinks.

For a grade block \([a,b]\), use \(G_a\) but use the **smaller** terminal
local support with grade cap \(H-Jb\). Its total cap is
\[
 V-J\min\left(d_+,\left\lfloor(R-\gamma)/D\right\rfloor,b\right).
\]
This support is contained in the actual terminal support for every factor
in the block. Its exact triangular rank is therefore a lower bound, the
required direction for subtraction in the quotient telescope. Checking
\[
 G_a+n\min_{0\le g\le d_++w}\{R_{J,b}(C-(b_0+J)g)-R_0(g)\}>0           \tag{5}
\]
suffices; here \(b_0\) denotes the marking price, to distinguish it from
the upper grade endpoint. The code names these two quantities separately.
The Lean lemma `grade_interval_lower_bound` records the ordered numerical
step. The exact rank formula and its geometric application are not
formalized in this file.

The new application uses \(H=57,000,000\) on the weight-13,
last-degree-two intervals. The source has
\((m,W,V,c)=(12,000,000,11,550,000,21,193,791,1,950,000)\),
and \(J=225,000\). The verifier subdivides (1) only when a block fails
(5), and prints every accepted block. These are certified blocks, not
samples of an unverified intermediate grade. The three new graded comparisons
use seven blocks each. Dividing each comparison by its own source scale
\(mZ\) gives:

| Degree interval for \(X\) | Ungraded minimum | Graded minimum |
|---|---:|---:|
| 5,104,591,184–5,272,363,341 | −95 | 1,256 |
| 5,607,907,656–5,691,793,735 | −917 | 602 |
| 5,691,793,735–5,775,679,814 | −527 | 1,078 |

## Choosing the stopping point by degree interval

The quotient telescope permits any stopping point with nonnegative
residual support caps. Different closed degree intervals may use different
stopping points: each produces a proper auxiliary within the same source
caps and hence with the same intersection charge.

For weight 13 and last degree one, use \(J=184,000\) on the first interval,
retaining the signed 10,000-step correction from the [signed-cap proof](pp26-curves.md). Split
the next interval at **5,687,599,454**. Its two pieces use \(J=180,000\)
and \(179,000\), respectively. Their normalized minimum margins are
**215** and **159**. Use \(J=180,000\) on the remaining intervals.
A single unchanged stop does not certify these same endpoints.

For every ungraded full-chain tail, the certificate extends the final
endpoint in integer increments of one million until its full-chain margin
exceeds 50. It rechecks the entire added segment with the stopped test.
The full-chain loss is nonincreasing in \(X\), so the printed final
endpoint covers the infinite tail. This is a finite exact search with a
checked output, not extrapolation.

## Completing and charging the earlier stages

The primary support is \((2369,2329,4154,401,11328)\), in the order
\((m,W,V,c,H)\). Middle becomes \((5391,5271,9550,886,26074)\); Early is
unchanged. The entry caps are \((143,80,13),(67,23,5),(47,16,4)\).
The replay reconstructs the 670 terminal triples and all primary cofactor
guards from these choices.

In Late, the cubic comparisons use
\((998500,972000,1766149,142500,4800000)\). The degree-26,
weight-12 quadratic uses \((1001000,980000,1766149,167000,4822000)\)
and rational loss slope \(13/17\). These supports fit within the old
charged total and derivative-weight caps. Every slope is checked against
its actual allowance before use.

For the twelve trace quadratics the same exact uniform inequality permits
any rational slope \(b/h\le(\gamma-U)/D\). The certificate chooses from a
finite rational menu and checks the inequality. All successful production
choices retain marking 1,000,000. The tight degree-18 and degree-21
weight-12 cases use slopes **16/23** and **18/25**, respectively. The degree-18, weight-12 trace needs
source weight cap **976,000**, replacing 974,800. Its larger proper
intersection charge is explicitly added. The high-contact Hankel and trace
alternatives, and all exceptional populations, are retained and rechecked.
The separate degree-24 graded quadratic keeps the prior 49-grade test.

The maximum total population charge is
\[
 154023412224411058775681354230021077995
 <154095187621958656428822154526901524485
 =\lfloor P/2^{128}\rfloor.
\]
It occurs at \((d,w,q)=(22,12,2)\), with reserve
**71775397547597653140800296880446490**. The smallest main stopped
margin is **159**; the independent 49-grade quadratic has minimum **9**
at grade 65 and contact 14. All earlier deletions and exceptional
populations are included in that charge.

The scalar argument uses only distinctness of evaluation points. Packing
vector coordinates into a new indeterminate preserves distinctness,
coordinate degree and joint agreement, so the same finite list cap applies
at every positive width. All characteristic guards are checked at the
minimum BLS budget, and hence hold at every prime \(p\ge P\).

## Reproduction and proof status

Run from the repository root, with assertions enabled:

```sh
python3 -B scripts/probes/probe_pp26_sharp.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSharp.lean
```

`--controls-only` runs 411 direct coefficient-width checks, 18 direct graded
refund enumerations, and 27 independent Taylor-matrix rank checks over
101, 1009 and the BLS scalar prime. The matrix checker expands the actual
forward substitution and performs modular Gaussian elimination; it does
not reuse the triangular-rank formula to obtain its expected matrix rank.
Small cases are regression tests, not evidence for field-uniform geometry.

The production verifier uses integer and rational arithmetic and imports
the existing fourth-order counting modules read-only. Its lattice sums use
the established exact rational-cone and residue-series formulas. The three
new Lean declarations have only `propext`, `Classical.choice` and
`Quot.sound` in their axiom reports. They prove counting and order facts;
they do not assert the production list theorem.

The remaining gap is the unrestricted exact quarter-rate first failure.
The separate degree-24 quadratic has only nine normalized margin units
left at grade 65; the gain here does not remove that obstruction to lowering
the agreement target substantially further with the same comparisons.
This argument retains the fourth-order geometric and population costs and
gives no failure witness, capacity theorem, or MCA conclusion.
