# What choosing the fifth site can change

For the [two-sided auxiliary-site test](paley-auxiliary-ratio.md), the ratio
$r=v/u$ is already fixed by the first four sites. Write $\pi$ for its law,
$q=p-1$, $D=|\operatorname{supp}\pi|$, so $D\le (N)_2^2$.
Allow any conditional law for the scaling of the chart given those four sites,
or even any probability matrix $P$ on $(\mathbb F_p^\times)^2$ with this ratio law.
The signed test is $K(u,v)=\chi(1-v/u)$.

## The optimum using a nuclear norm

For every such $P$,
$$
        \|P\|_*\ \ge\ \frac1q\sum_{\psi}|\widehat\pi(\psi)| ,
        \qquad \widehat\pi(\psi)=\sum_r\pi(r)\psi(r).
$$
Equality is attained by the uniform independent scaling, which gives
$P_0(u,v)=\pi(v/u)/q$. Indeed simultaneous multiplication of both indices by
a uniform scalar averages $P$ to $P_0$, preserving the test and contracting
the nuclear norm by convexity. Multiplicative Fourier diagonalization gives
the asserted value. In particular a change of scale, even an adaptive one,
cannot improve an argument that only uses $\sqrt p\,\|P\|_*$.

The obstruction is stable. For any real array $Q$ within entrywise
$\ell^1$ error $\xi<1$ of $P$, one has
$$
                         \|Q\|_*\ge(1-\xi)/D .
$$
The zero-one mask of $v/u\in\operatorname{supp}\pi$ pairs with $Q$ to at least
$1-\xi$, and has operator norm $D$ by row and column sums. More generally
one may use any set $R$ of ratios and replace the lower bound by
$(\pi(R)-\xi)/|R|$. Hence when $N=o(p^{1/8})$ no argument using only
$\sqrt p\,\|Q\|_*$ plus a bounded approximation error below one can get a
power saving, for **any** original rectangle. The same holds with
$\sqrt{\operatorname{rank} Q}\,\|Q\|_F$ replacing the nuclear norm.

## Barrier for the particular product-mixture criterion

There is a wider obstruction to the sufficient estimates displayed in the auxiliary-site note. If $e$ is uniform on a prescribed $M$-set with the four sites excluded and $M\ge5$, each row marginal of $P$ is at most $1/(M-4)$ by injectivity of the scale as a function of $e$. With independent full-field scaling the bound is $1/q$ instead. If a mixture $Q=\sum_{i=1}^k\lambda_i f_i\otimes g_i$ of product probabilities approximates $P$ within total variation $\eta<1/3$, then
$$
                      k\ge (1-3\eta)(M-4)/(2D).
$$
Indeed remove rows whose $Q$-marginal exceeds twice the $P$-marginal. The removed $Q$-mass is at most $2\eta$. On the remaining rows each $\lambda_i f_i$ is bounded by $2/(M-4)$. Each column of the support mask contains only $D$ rows, so the remaining contribution of any component to the mask is at most $2D/(M-4)$. The required mass is at least $1-3\eta$. For full-field scaling replace $M-4$ by $q$.

The criterion using $D_1=1/(N\sqrt M)$ therefore has
$\sqrt{pk}D_1\gg\sqrt p/N^3$ whenever $\eta\le1/4$. This cannot save a power for $N\le p^{1/6}$. For the alternative $D_2$ with $M\le\sqrt p$,
$\sqrt{pk}D_2\ge p^{3/10} N^{-8/5}$ already by $k\ge1$, insufficient for $N\le p^{3/16}$. Thus neither displayed estimate removes this obstruction at small polynomial sizes. The distinction between the $1/8$ and $1/6$ barriers matters because using the exact Frobenius norm in place of $D_1$ can improve the criterion.
