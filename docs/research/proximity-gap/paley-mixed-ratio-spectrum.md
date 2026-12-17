# A sufficient test on the original mixed-ratio histogram

Take disjoint $A,C\subset\mathbb F_p$ of sizes $m,n\ge2$. Sample distinct ordered $a,a'\in A$ and distinct ordered $b,b'\in C$ independently. Define
$$
 X=\frac{(a-b)(a'-b')}{(a-b')(a'-b)},\qquad
 Y=1-X=\frac{(a-a')(b'-b)}{(a-b')(a'-b)},\qquad k=\mathbb E\chi(X).
$$
The second parameter uses the two internal edges and two crossed edges. Its law $\nu$ and the law $\mu$ of $X$ have the same collision probability $c$. Write $D$ for the normalized Paley operator norm on $A\times C$. The [four-cycle expansion](paley-active-pair-types.md#positive-spectral-contributions) gives
$$
 D^4\le (m+n-1)/(mn)+|k|.
$$

## Deleting strong phase matrices

For a multiplicative character $\theta$ put $V_\theta=\mathbb E\theta(Y)$. The following is an exact identity from multiplicative Fourier inversion,
$$
 k=\frac{1}{p-1}\sum_\theta J(\chi,\bar\theta)V_\theta.
$$
Since every Jacobi sum here has size at most $\sqrt p$, the absolute cost of any $s$ terms is at most $\sqrt{psc/(p-1)}$ by Parseval. This gain concerns the original quadruples. No independent copy or random dilation of $X$ is needed.

Let $H$ be the characters having normalized operator norm at least $\delta$ on the same $A\times C$, with $0<\delta\le1$ and $\delta^4\ge2(1/m+1/n)$. Then $|H|\le4(p-1)c/\delta^8$. Indeed each such character has $\mathbb E\theta(X)\ge\delta^4/2$ by the fourth trace expansion, and $\sum_\theta |\mathbb E\theta(X)|^2=(p-1)c$. For an integer $r\ge1$ write $H^r$ for the products of $r$ members. Thus
$$
 |k|\le
    \frac{2^r\sqrt p\,(p-1)^{(r-1)/2}c^{(r+1)/2}}{\delta^{4r}}
      +\frac{\sqrt p}{p-1}\sum_{\theta\notin H^r}|V_\theta|.          \tag{1}
$$
Every phase matrix in the second term still has small normalized operator norm after multiplication entrywise by any product of at most $r-1$ of the strong ones. Otherwise closure of $H$ under inversion and $1\in H$ put its character in $H^r$. The same holds for restrictions with the original normalization. If $p^{r/(r+1)+\gamma}\le mn\le p/2$, $\min(m,n)\ge p^\beta$ for fixed $\beta,\gamma>0$, and $\delta=p^{-\min(\beta,\gamma)/8}$, the [crossed-grid estimate](paley-active-pair-types.md#an-exact-identity-for-the-coefficients) $c\ll1/(mn)$ bounds the first term by $O_r(p^{-\gamma/2})$.

## A robust test with a selectable chart

There is a sufficient test avoiding phase alignment entirely. For a complex function $v$ on $\mathbb F_p^\times$ use the unnormalized Mellin transform $\widehat v(\theta)=\sum_y v(y)\theta(y)$. Then
$$
 |k|\le \|\nu-v\|_1+\frac{\sqrt p}{p-1}\sum_\theta |\widehat v(\theta)| .      \tag{2}
$$
This follows by using $v$ in the Jacobi identity and bounding the residual in absolute value. In particular one may discard an arbitrary signed error of small total mass before estimating the Fourier sum. The test requires no quadratic character evaluations on the rectangle. The remaining Fourier coefficients may be obtained by a discrete Fourier transform of the histogram in discrete-log order.

More generally permit any collection of centers $s\in\mathbb F_p^\times$ and complex functions $v_s$ on $\mathbb F_p^\times$, extended by zero at zero. Then
$$
 |k|\le
 \left\|\mu(x)-\sum_s v_s(1-x/s)\right\|_{\ell^1(\mathbb F_p)}
 +\frac{\sqrt p}{p-1}\sum_{s,\theta}|\widehat v_s(\theta)|.         \tag{3}
$$
The change $x=s(1-y)$ only adds the sign $\chi(s)$ in the Jacobi identity. Minimization over any prescribed set of centers is a finite convex optimization problem. A single-center bound (2) of $p^{-\sigma}$ or a certificate of this cost in (3) gives
$$
                         D\le(1/m+1/n+p^{-\sigma})^{1/4}.
$$
All the terms are computed on the original histogram.

One concrete certificate uses a signed mixture of multiplicative convolutions $v_s=\sum_j w_{sj} P_{sj}*Q_{sj}$ of probability distributions. Here each convolution is the law of a product of independent draws. By Cauchy and Parseval the second term of (3) is at most
$$
                   \sqrt p\sum_{s,j}|w_{sj}|\,\|P_{sj}\|_2\|Q_{sj}\|_2 .
$$
The approximation is of the one-dimensional histogram, with no independence hypothesis about the actual four sampled labels. The criterion also permits error in the histogram before the convolution test.

## Size and limitations of the test

The unmodified Fourier test works for random disjoint rectangles already at $mn\ge p^{1/2+\gamma}$. For $p>7$ and $L=(m)_2(n)_2$, uniform disjoint sets satisfy
$$
 \mathbb E c\le\frac4L+\frac1{p-7}.
$$
Indeed, fill the $m+n$ slots by a random injection. Two independent ordered quadruples of slots use the same four slots with probability $4/L$. Otherwise expose the labels of the two quadruples except for one slot of the second absent from the first. At most seven labels are fixed, and equality of cross-ratios determines at most one value for the remaining slot. Parseval and Cauchy give
$$
 \mathbb E\sum_\theta |V_\theta|
 \le 1+\sqrt{(p-2)\left(4(p-1)/L+6/(p-7)\right)} .
$$
Consequently (2) with $v=\nu$ has expected cost $O(p^{-1/2}+\sqrt p/(mn))$. Markov gives a power saving with probability tending to one for any fixed $\gamma>0$.

At the level of probability laws the test can allow large deviations from uniformity. For example take $Y$ uniform on $g,g^2,\ldots,g^M$, where $g$ generates $\mathbb F_p^\times$ and $M=\lfloor p^{1/2+\gamma}\rfloor$, $0<\gamma<1/2$. The geometric sum gives
$$
 \sum_\theta |V_\theta|\le1+\frac{p-1}{M}\sum_{j\le(p-1)/2}\frac1j.
$$
Thus (2) saves a power although the distance from uniform tends to one. If inversion symmetry of $X$ is desired, average this law of $X=1-Y$ with the law of its reciprocal. The two contributions to $k$ are identical, and the same estimate applies by splitting the histogram into these two parts before using (2) in the two orientations. These examples are probability laws. No claim is made that an actual rectangle realizes them.

Conversely the unmodified test can be large even for good rectangles. Fourier inversion gives $\sum_\theta |V_\theta|\ge(p-1)\max_y\nu(y)\ge(p-1)/L$. In particular (2) with $v=\nu$ costs at least $\sqrt p/L$. For balanced sizes below $p^{1/8}$ this obstructs that specific test. None of these estimates proves the second term of (1) small for arbitrary rectangles.

## Exact checks

[The integer verifier](../../../scripts/probes/probe_paley_mixed_ratio_spectrum.py)
compares both histograms, checks the trace formula and tests Jacobi
inversion at all nonzero centers. It accounts separately for the
mass at the center. The random-set collision inequality is checked
by exhausting all disjoint rectangles of sizes $(2,2)$ and $(2,3)$
over the field of order 11. The verifier also samples larger rectangles.

    python3 -B scripts/probes/probe_paley_mixed_ratio_spectrum.py
