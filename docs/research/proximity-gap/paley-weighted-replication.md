# Restricting a biased rectangle before replication

The [orbit covering calculation](paley-orbit-covering-barrier.md) gives a sparse set on which a covering strategy is inefficient. To address a possible inverse argument, one needs a similar set **inside any hypothetical counterexample**, preserving its bias. This is possible even if the chart and projective moves are chosen after seeing the restriction. We then give a lower bound for the cost of adding individual operator estimates even when their exact norms are available.

## Sample inside the rectangle

Let $A,B\subseteq\mathbb P^1(\mathbb F_p)$ have sizes at least $p^\alpha$, and fix $0<\beta<\alpha/2$, $m=\lfloor p^\beta\rfloor$. For any real kernel $K$ with $|K|\le1$, there are $m$-subsets $U\subseteq A,V\subseteq B$ with
$$
 |\mathbb E_{U\times V}K|\ge |\mathbb E_{A\times B}K|-O(p^{-4}).
$$
Each of $S=U,V$ satisfies, for $C=C(\alpha,\beta)$,
$$
 |S\cap gS|\le C\quad(g\in\mathrm{PGL}_2(\mathbb F_p),\ g\ne 1),
 \qquad
 |S\cap TX|\le C(x+t)+3p^{-(\alpha-\beta)/2}xt .                     \tag{1}
$$
Here $X$ is any $x$-point template, $T$ is any collection of $t$ projectivities, and $TX$ is the union of the images. In particular every orbit representation with both parameters polynomially large has a power loss in occupancy.

Sample both sides independently and uniformly without replacement. Write $N$ for one original size. A nonidentity map fixes at most two points. The directed edges $u\mapsto gu$ away from fixed points have indegree and outdegree at most one. Selecting an edge and deleting all edges incident to its endpoints removes at most three edges. Hence overlap greater than $3k+2$ forces $k$ disjoint edges with all endpoints sampled. Their probability for a fixed map is at most
$$
               \binom Nk (m/N)^{2k}\le (m^2/N)^k/k!.
$$
Take $k>7/(\alpha-2\beta)$ and union bound over fewer than $p^3$ maps.

For $x,t\ge1$ put $\lambda=(\alpha-\beta)/2$,
$j=\lceil 3p^{-\lambda}xt\rceil+\lceil 10(x+3t+8)/\lambda\rceil$.
A fixed union meets the sample in at least $j$ points with probability at most $(emxt/(Nj))^j\le p^{-\lambda j}$ by counting subsets. There are at most $(p+1)^xp^{3t}$ unions for fixed $x,t$. Summing gives failure probability $O(p^{-4})$, including both sides. Orient $K$ by one overall sign. The sampled mean has expectation equal to the original oriented mean. Since it lies in $[-1,1]$, conditioning on success reduces its expectation by at most $O(p^{-4})$. Some sample achieves the asserted bound.

## A cost even for exact norms

Use $S$ as one side, $|S|=m\ge2$, and any $m$-site partner $B'$. Write $P$ for the projective determinant character matrix. Choose distinct projectivities $g_i$ and weights $w_i>0$ summing to one. At each center $z$ consider the full block
$$
        R_z(i,b)=\sqrt{w_i}\,P(g_i z,b),\qquad b\in B'.
$$
Allow arbitrary complex reconstruction coefficients $c_{zi}$ supported on $g_i z\in S$, with $\sum_{z,i:\ g_i z=a}c_{zi}=1$ for each $a\in S$. Define
$$
 h_z^2=\sum_i |c_{zi}|^2/w_i,\qquad L=\frac1m\sum_z h_z^2 .
$$
For example $c_{zi}=w_i1_S(g_i z)$ gives $L=1$. For unit-modulus vertex signs the triangle inequality and individual block norms charge
$$
       \mathcal C=\sqrt m\sum_z \|R_z\|_{2\to2}h_z .
$$
Then
$$
         \frac{\mathcal C}{m^2}\ge
                     \sqrt{\frac{1-1/m}{(1+C)L}} .                    \tag{2}
$$

Indeed set $q=\sum_i w_i^2$ and $r_z=\sum_i w_i1_S(g_i z)$. Counting overlaps under $g_jg_i^{-1}$ gives $\sum_z r_z=m$ and $\sum_z r_z^2\le mq+C(1-q)$. By reconstruction, Cauchy and Hölder,
$$
 m\le\sum_z\sqrt{r_z}h_z
     \le(\sum_z r_z^2)^{1/4}(\sum_z h_z)^{1/2}(\sum_z h_z^2)^{1/4}.
$$
Each row of $P$ has at most one zero on $B'$. Taking the largest weighted row, and also dividing the squared Frobenius norm by $m$, gives $\|R_z\|^2\ge(m-1)\max(q,1/m)$ since $\max_i w_i\ge q$. Substitute these estimates and use $mq+C(1-q)\le(1+C)m\max(q,1/m)$ to obtain (2).

For the ordinary replication in [the affine argument](paley-affine-amplification.md#one-set-with-bounded-doubling) the steps at a fixed dilation are translations. The lower bound applies for each dilation separately. Even exact full-block estimates combined in this way cannot yield a power saving when $L=p^{o(1)}$. Restricting rows separately at each center or retaining cancellation between centers is outside this deduction. Thinning preserves hypothetical bias. It provides no example of actual Paley bias.
