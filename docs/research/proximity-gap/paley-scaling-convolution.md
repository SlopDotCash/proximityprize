# Convolution of the scaling law lowers the threshold to one fifth

Use the [six-site notation](paley-six-site-spectrum.md) and its
distinct-column and distinct-row refinement. In the same size range
$4N^2\le p$, let $Z$ denote either $X$ or $1-X$. For every fixed
$0<\gamma<3/10$, if $N\ge p^{1/5+\gamma}$ there exists $\sigma>0$
depending only on $\gamma$ such that
$$
 \boxed{\quad
 \mathbb E\left|\sum_{\theta\in H} a_\theta\theta(Z)\right|
 \ll_\gamma p^{-\sigma}
 \quad (|H|\le p^{1/2+\sigma},\ |a_\theta|\le p^{-1/2}).
 \quad}                                                         \tag{1}
$$
This allows arbitrary choices even from the weak phase matrices, and
any further weight of modulus at most one on the original quadruples.
Also, the number of characters with normalized operator norm at least
$p^{-\sigma}$ on the original rectangle is $O_\gamma(p^{1/2-\sigma})$.
Both statements are unconditional deductions using the incidence
estimates in the six-site argument. A power saving for the sum over
all remaining characters is open.

## A reusable inequality for every scaling law

Let $W$ be any weight on quadruples with $|W|\le1$, and set
$$
 \nu(z)=\mathbb E W\mathbf1_{Z=z},\quad
 D_\theta=\sum_z\nu(z)\theta(z),\quad
 Q_k=\|\nu^{*k}\|_2^2
     =\frac1{p-1}\sum_\theta|D_\theta|^{2k},\qquad k\ge1.
$$
The convolution is on the multiplicative group, with counting measure.
Order the $p-1$ magnitudes as $d_1\ge d_2\ge\cdots$. Take the first
$i$ frequencies as $I$, and put $h=(p-1)/i$. Then
$$
 d_i^{12(k+1)}
 \ll N^{-4}+N^{-5} Q_k^2(h^4\log(2p)+h^6/p).                    \tag{2}
$$

To see this, choose $|c_\theta|=1$ so
$c_\theta D_\theta\overline{D_\theta}^{\,k}=|D_\theta|^{k+1}$.
Use
$$
 K(v)=i^{-1}\sum_{\theta\in I} c_\theta\theta(v),\qquad
 F(u)=\mathbb E W K(Z/u)
     =i^{-1}\sum_{\theta\in I}c_\theta D_\theta\overline{\theta(u)} .
$$
Both have modulus at most one and squared counting norm at most $h$.
The nonnegative scaling mass $q(u)=|\nu^{*k}(u)|$ has total at most one.
Add a dummy zero row for the missing mass at every row label. Then
$$
 \sum_u q(u)|F(u)|\ge
 \left|\sum_u\overline{\nu^{*k}(u)} F(u)\right|
 =i^{-1}\sum_{\theta\in I}|D_\theta|^{k+1}\ge d_i^{k+1}.
$$
Use the matrix entries $\sqrt{|F(u)|}|K(Z/u)|$ in the six-site
argument. Their mean $m$ is at least
$(1-1/N)\sum_u q(u)|F(u)|^{3/2}\ge(1-1/N)d_i^{3(k+1)/2}$,
since $\mathbb E|K(Z/u)|\ge|F(u)|$ and the mixed chart zeroes its
diagonal. The distinct-row and distinct-column argument bounds $m^8$
by $O(N^{-4})$ plus a constant times the squared distinct-sextuple
expectation. In the collinear count use coordinate weights
$|F(1/z)|^2$ at the first point and $|K(z)|^2$ at the others.
All incidence estimates apply verbatim. The squared counting norm
of the law on arrays and two scales is now $O(N^{-5}) Q_k^2$,
since $\sum q^2=Q_k$. This proves (2) even for complex $W$.

## Iterating the bound

For $i\ge\sqrt p$ the $h^6/p$ term is at most $h^4$.
Sum the minimum of one and the bound (2), retaining the trivial
estimate for the first $\lceil\sqrt p\rceil$ terms. This yields
$$
 Q_{6(k+1)}
 \ll p^{-1/2}+N^{-4}+N^{-5/4}Q_k^{1/2}(\log(2p))^{1/4}.           \tag{3}
$$
Here $\sum_{i\ge1}\min(1,(R/i)^4)\ll R$ follows by splitting at $R$.
Initially $Q_1\ll N^{-2}$ by the four-site collision bound, since
$|\nu|$ is dominated by the ratio law. For $k_0=1$,
$k_{j+1}=6(k_j+1)$, induction in (3) gives
$$
 Q_{k_j}\ll_j p^{-1/2}+p^{-1/2+1/(10\cdot2^j)}(\log(2p))^{1/2}
$$
using just $N\ge p^{1/5}$. Fix $j$ with $1/(10\cdot2^j)<\gamma$
and put $k=k_j$, so $Q_k\ll_\gamma p^{-1/2+\gamma}$.

Put $i_0=\lceil p^{1/2-\gamma/8}\rceil$. For $i\ge i_0$ the
second term in (2) is
$O_\gamma(p^{-5\gamma+2\gamma+6\gamma/8}\log(2p))$.
Since $N^{-4}\le p^{-2\gamma}$ we get
$d_{i_0}\ll_\gamma p^{-\gamma/(6(k+1))}$.
Choose $\sigma=\gamma/(48(k+1))$.
For any $W$ the weighted average of the sum in (1) has magnitude
at most
$$
 p^{-1/2}(i_0-1)+p^\sigma d_{i_0}
 \ll_\gamma p^{-\gamma/8}+p^{-7\sigma}.
$$
Taking $W$ to align the sum proves (1).
For $Z=X$ and $W=1$, a phase matrix of normalized operator norm at
least $p^{-\sigma}$ has $D_\theta\ge p^{-4\sigma}/2$ for large $p$
by the fourth trace expansion. Since this exceeds $d_{i_0}$,
the count is at most $i_0-1$, as claimed.

## Small-field checks

[The convolution probe](../../../scripts/probes/probe_paley_scaling_convolution.py)
uses complex floating-point arithmetic to test both charts and convolution
orders 1, 2, 3 and 12. It samples 32 cases. These finite tests check
the identities and inequalities used in the proof. They do not establish
the asymptotic exponent or control the full sum.

    python3 -B scripts/probes/probe_paley_six_site_spectrum.py
    python3 -B scripts/probes/probe_paley_scaling_convolution.py

[The endpoint inverse theorem](paley-endpoint-symmetry.md) describes
necessary structure for a failure of this estimate at exponent $1/5$.
