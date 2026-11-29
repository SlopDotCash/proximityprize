# The exact two-head MCA window at every large dyadic length

Let $n=2^\nu$ with $\nu\ge30$, let $k\ge2$ with $k+2a=n$ and $3k<n$, and let $\mathbb F$ be
**any** finite field carrying a smooth evaluation domain of length $n$. Write
$B=\lfloor|\mathbb F|/2^{128}\rfloor$. Whenever
\[
  \lfloor B/2\rfloor+T(n,k)\le n+1,\qquad T(n,k)=\Bigl\lfloor\tfrac{n+3(k-1)+\mu-1}{3}\Bigr\rfloor+1
\]
(the two-interpolant agreement count, margin $\mu\in\{3,4,5\}$), the first failing MCA error
count at tolerance $2^{-128}$ is
\[
  \min\bigl(B,\max(a,\lfloor B/2\rfloor)\bigr),
\]
at every positive interleaving width, and the safe real radii are exactly the smaller ones.
At $\nu=30$ this is `SmoothTwoHeadProduction.curve`; the length restriction is removed.

## The three prize rates

At $k=n/4,\ n/8,\ n/16$ the margin is $\mu=3$, so the window is every budget
$0\le B\le W=2J+1$ with
\[
  J(n,k)=n-k-\Bigl\lfloor\frac{n-1}{3}\Bigr\rfloor,\qquad
  12J=5n+4+4r,\quad 24J=13n+8+8r,\quad 48J=29n+16+16r
\]
at rates $1/4,1/8,1/16$, where $r=(n-1)\bmod 3=\nu\bmod2$. Thus $J\approx\frac5{12}n,\frac{13}{24}n,
\frac{29}{48}n$. At $n=2^{30}$: $W=894{,}784{,}855$, $1{,}163{,}220{,}311$, $1{,}297{,}438{,}039$.
For odd $\nu$ the window is two budgets longer than the margin-5 endpoint
$2(U+1)+1$ of [three-rates-two-head-window.md](three-rates-two-head-window.md).

## The saturated quarter-rate step

The rate-$1/4$ figure $894{,}784{,}857$ at $n=2^{30}$ in the ledger is two budgets beyond $W$.
The budgets $2J+2$ and $2J+3$ (first failure $J+1$) need the exact numerator $2(J+1)$ at the
saturated count $e=J$. There $t=n-J$ has interpolation margin $\Delta=3t-3(k-1)-n=2$ for even
$\nu$ and $1$ for odd $\nu$, below the margin $3$ that `DoubleQuadraticThreshold` requires.

**For $n\equiv1\pmod 3$ (even $\nu$) the step lifts.** Put $m=(n-1)/3$, so $t=k+m$ and $J=3k-m$.
`UniformQuarterSaturatedStep` re-proves the length-$2^{30}$ argument of
`QuarterRateTwoRichFloor.saturated_exact_cap` symbolically: an asymmetric heavy pair from a
value-degree-two interpolant of scalar degree $k+2$, then a fresh-pair count. The interpolant's
coefficient surplus is exactly $2$, the polynomial identity $4k^2+12k+2>4k^2+12k$ under $3m+1=4k$;
every other check is linear in $k$ and $m$. In characteristic above $2k+4m\approx11n/6$ the
numerator at $e=J$ is exactly $2(J+1)$, so the window is every budget $0\le B\le W+2$.

On smooth domains that characteristic is automatic. The two saturated budgets put $|\mathbb F|$ in
$[2^{128}(5n+16)/6,\ 2^{128}(5n+28)/6)$. There, every $p<2^{\nu+1}-1$ allowed by the two-adic
congruences is excluded by size alone: $e=2$ with $126\le\nu\le129$, $e=3$ with $63\le\nu\le65$,
$e=4$ with $\nu\in\{42,43\}$, $e=5$ with $31\le\nu\le33$. No primality certificate is needed. So
at rate $1/4$ and even $\nu\ge30$ the first failure is $\min(B,\max(a,\lfloor B/2\rfloor))$ on
every smooth domain over every finite field for $0\le B\le 2J+3$. At $\nu=30$ this is
`SmoothQuarterTwoHeadWindow.complete_curve`.

**For odd $\nu$ the method fails.** With $\Delta=1$ the value-degree-two interpolant needs scalar
degree about $n/2$. Then the cubic-factor exclusion $3s+42<2(J+1)$ fails. The window proved
at odd $\nu$ ends at $W$.

The ledger's sixteenth-rate value $1{,}297{,}438{,}041=W+2$ at $n=2^{30}$
(`SixteenthSaturatedHeads`, built on `ThreeHeadDeficitWindow`) is also not lifted here.

## What depended on $n=2^{30}$

The spike and plateau ($B\le 2a+1$, `ApolarAllFieldPlateau.classification`) hold on every
domain over every field. The two-head regime (`DoubleQuadraticThreshold.classification`) holds
for every $n\ge65536$ once no integer $1\le i\le n-k$ vanishes in $\mathbb F$. The only
length-specific step was the characteristic bound `SmoothCubicCharacteristic.characteristic`,
a two-adic argument with a 64-candidate certificate at $\nu=30$. It is replaced by:

**Lemma.** Let $p$ be prime, $e\ge1$, $\nu\ge30$, $2^\nu\mid p^e-1$ and
$2^{\nu+129}/3<p^e<2^{\nu+129}$. Then $p\ge2^\nu-1$.

In the two-head regime $3|\mathbb F|\ge 3\cdot2^{128}(2a+2)>2^{128}\cdot2n$ and
$|\mathbb F|<2^{128}(B+1)\le2^{128}\cdot2n$, so the lemma gives $p\ge n-1>n-k$.

*Proof.* If $e$ is odd, the order of $p$ modulo $2^\nu$ divides $e$ and $\varphi(2^\nu)=2^{\nu-1}$,
so $p\equiv1\pmod{2^\nu}$. For even $e$, lifting the exponent gives
$v_2(p-1)+v_2(p+1)+v_2(e)\ge\nu+1$, and one of $v_2(p\pm1)$ is $1$, so $2^{\nu-v_2(e)}\mid p\mp1$.
Suppose $p<2^\nu-1$.
* $v_2(e)=1$: then $p\ge2^{\nu-2}$. If $e\ge6$ then $p^e\ge2^{6\nu-12}\ge2^{\nu+129}$. If $e=2$
  then $p=2^{\nu-1}\pm1$, and the window forces $128\le\nu\le132$. Each of the ten candidates is
  outside the window, or composite: $3\mid2^{129}+1$, $7\mid2^{129}-1$, $3\mid2^{130}-1$.
* $v_2(e)=2$: then $p\ge2^{\nu-3}$; $e\ge12$ is impossible by size. If $e=4$, the window forces
  $43\le\nu\le46$ and $p=c\,2^{\nu-2}\pm1$ with $c\le3$. Only $2^{43}\pm1$ (at $\nu=44$) lie in
  the window, and $3\mid2^{43}+1$, $431\mid2^{43}-1$.
* $8\mid e$: apply the lift to $x=p^{e/8}$ with exponent $8$; then $x\ge2^{\nu-4}$ and
  $p^e=x^8\ge2^{8\nu-32}\ge2^{\nu+129}$. $\square$

A brute-force enumeration for $30\le\nu<140$ and even $e<200$ returns exactly the five
in-window candidates above, all composite.
[Enumeration and endpoint check](../../../scripts/probes/probe_uniform_two_head_characteristic.py)

## Other forms

On injective domains the same window holds for every $n\ge65536$ under the explicit hypothesis
$\operatorname{char}\mathbb F>n-k$ (used only when $B\ge2a+2$), at every tolerance $1/Q$, $Q\ge2$.
Over prime fields the hypothesis follows from the budget. The exact grid probability on the whole
window is $(e+1)/|\mathbb F|$ for $e<a$ and $\min(|\mathbb F|,2(e+1))/|\mathbb F|$ for
$a\le e\le J-1$. The support-rank evaluator returns the same first failing count.

| Statement | Lean theorem |
|---|---|
| Characteristic lemma | `dyadic_characteristic`, `smooth_dyadic_characteristic` |
| Injective domains, explicit characteristic | `uniform_window`, `uniform_mass`, `rate_uniform_window` |
| Prime fields | `prime_uniform_window` |
| Smooth domains, every field | `smooth_uniform_window_of_length`, `smooth_rate_uniform_window_of_length` |
| Rank evaluator | `smooth_uniform_rank_answer`, `smooth_rate_uniform_rank_answer` |
| Endpoints | `twoHeadLastCount_closed`, `twoHeadLastCount_dyadic`, `production_endpoints` |
| Saturated quarter-rate step | `uniform_saturated_cap`, `uniform_saturated_mass`, `uniform_saturated_classification` |
| Quarter-rate window to $W+2$ | `quarter_extended_window`, `smooth_quarter_extended_window`, `production_extended_endpoint` |
| Saturated-window characteristic | `saturated_characteristic`, `smooth_saturated_characteristic` |

[Lean: `UniformTwoHeadThreshold`](../../../ArkLib/Research/ProximityGap/Frontier/UniformTwoHeadThreshold.lean) ·
[Lean: `UniformQuarterSaturatedStep`](../../../ArkLib/Research/ProximityGap/Frontier/UniformQuarterSaturatedStep.lean)
