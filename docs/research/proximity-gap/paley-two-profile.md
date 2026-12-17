# Comparing both ordered singular vectors

For arbitrary sets of sizes $m,n$ in an odd prime field, write
$$
 D=\frac{\|(\chi(a-b))_{a\in A,b\in B}\|_{\mathrm{op}}}{\sqrt{mn}},
 \qquad l=\min(m,n)\ge4.
$$
Then
$$
 \boxed{D\le0.87833+8e,\qquad
 e=\left(\frac{p-1}{2mn}-\frac12\right)_++\frac1{2l}+\frac1{l^2}.}       \tag{1}
$$
Consequently $\limsup D^2\le0.7714635889$ for $l\to\infty$ and $\liminf mn/p\ge1$. This improves the earlier [single-prefix operator bound](paley-prefix-operator.md) of $0.77465307\ldots$ at $m,n\sim\sqrt p$. The [joint fourth trace bound](paley-joint-trace.md) separately controls the sum of fourth powers of all normalized singular values. Equation (1) bounds every even moment $L$ in the [small-template covariance](paley-cubic-covariance.md) by $D^2$, though at order two the separate trace estimate is stronger. No power saving results here.

The argument is written with an [integer certificate](../../../scripts/probes/probe_paley_two_profile.py). The input specific to prime fields is the signed determinant estimate applied in both directions.

## Transferring a prefix between the two sides

Equip both sets with uniform probability. Let $M$ take the average against the character matrix from columns to rows, so $D$ is its operator norm. For every signed indicator $f$ of a proportion $z$ of sites, in either orientation, the [finite signed prefix inequality](paley-joint-trace.md#signed-prefixes) gives
$$
           \|Mf\|_2^2\le F(z)+e,\qquad
           F(z)=z^2-(z-1/2)_+^2.
$$
We also have $|Mf|\le z$. For either side, the decreasing profile of a vector means its absolute coordinates in decreasing order as a step function on $[0,1]$ with equal step lengths.

We exhibit one decreasing positive step function $d$ with $1/2\le d\le1$ and primitive $H(z)=\int_0^z d$. For every $z\in(0,1]$ and every function $0\le g\le z$ with $\int g^2\le F(z)+e$, it satisfies
$$
                 \int d g\le(0.87833+8e)H(z).                        \tag{2}
$$
Take real unit singular vectors $u,v$ with $Mv=Du$, $M^*u=Dv$, and write $u^*,v^*$ for their profiles. Let $C$ be the least common constant with
$$
 \int_0^z u^*\le C H(z),\qquad \int_0^z v^*\le C H(z)
$$
for every $z$. This positive constant is attained on one side at a positive endpoint of a whole number of vector steps. Indeed the numerator is piecewise linear between such endpoints and the denominator is concave. Suppose the row side attains it. Taking $f$ with the signs of $u$ on this row prefix gives, for $g$ the profile of $M^* f$,
$$
         DCH(z)=\langle f,Mv\rangle
             \le\int v^* g\le C\int d g.
$$
The first inequality is rearrangement. For the second, write the decreasing step function $g$ as a positive combination of prefix indicators. The other orientation is identical. Canceling $CH(z)$ and applying (2) proves (1).

## Exact certificate for (2)

Let $N=1024$, $S=10^{11}$ and $R/W=87833/100000$. The script proposes positive integer heights $h_0,\ldots,h_{N-1}$ for $Sd$ on the equal grid. Floating-point iteration only proposes the integers. The verification checks decreasing order, $S/2\le h_i\le S$, $h_i=S$ on the first half and $W\sum h_i\le RNS$. These checks imply (2) for $z\le1/2$ using $g\le z$.

For $j\ge N/2$ take $z\in[j/N,(j+1)/N]$. Use an integer $0<t\le 2S$ from the script for this cell and set $b=t/S$. For $0\le w\le1$,
$$
         d w\le b w^2/2+
          \begin{cases}d-b/2 & d\ge b,\\ d^2/(2b)&d<b.\end{cases}
$$
Apply this to $w=g/z$, multiply by $z$ and integrate. With
$$
          U=\sum_i\begin{cases}2t h_i-t^2 & h_i\ge t,\\ h_i^2 & h_i<t,\end{cases}
$$
the resulting upper bound is
$$
           \frac{zU}{2tNS}+\frac{t(z-1/4)}{2Sz}+\frac{te}{2Sz}.
$$
The last term is at most $8eH(z)$ since $z\ge1/2$ and $H(z)\ge z/2$. For the first two subtract $(R/W)H(z)$ and multiply by $8WtNSz$. The polynomial to be checked nonpositive is
$$
 (4WU-8RtNh_j)z^2+
 \left(4Wt^2N-8Rt\left(\sum_{i<j}h_i-jh_j\right)\right)z-Wt^2N .
$$
The script checks each endpoint by integer arithmetic and the discriminant if the parabola opens down with vertex in the cell. All 512 intervals pass. Thus the numerical argument applies also to arbitrary finite sizes with prefix points between grid endpoints.
