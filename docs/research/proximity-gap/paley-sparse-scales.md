# Sparse changes preserve both averaging arguments

The [scalar list reduction](paley-folded-list.md) tests single rows at a prescribed linear map. Two ways of varying that map are now available. The [quadratic pencil bounds](paley-prescribed-pencils.md) include some parameter-dependent signs. The [projective surface estimate](paley-projective-surfaces.md) permits all signs. Can their conclusions together force cancellation at the linear map?

There is a counterexample to this inference. It uses the same modified scalar function for every occurrence of the character in the estimates. It even permits picking projective lifts after choosing the matrix. The changed function loses exact multiplicativity. This matters because multiplicativity gives the true Legendre character far more constraints than the numerical bounds below.

Let $S\subseteq\mathbb F_p^\times$ have size $s$, and let $\psi$ agree with $\chi$ off $S$ with arbitrary signs on $S$. We first prove stability for the surface theorem when $s^6\le p$, and then for the three pencil moments when $s\le\sqrt p$.

## Arbitrary row and column scales on a surface

Keep the notation and exponents of [the surface theorem](paley-projective-surfaces.md). For each $T$ and arbitrary nonzero $u_x,v_y$ consider the normalized operator norm of
$$
             \left(\psi\left(u_xv_y\det[\widetilde x,\widetilde{T(y)}]\right)\right)_{x,y}.
$$
Here and below the normalization divides the usual norm by $\sqrt{mn}$. At most $2p^{1+\xi}/\max(m,n)$ maps on any given surface can have this norm at least $2p^{-a}$ for **some** choice of scales. The scales may depend on every parameter, including $T$.

For the genuine character the scales only change vertex signs and the surface theorem applies. A difference of normalized operator norms of at least $p^{-a}$ requires a fraction at least $\lambda=p^{-2a}/4$ of entries in $S$ by the Frobenius bound. More generally, for $s^6\le p$ and this $\lambda$, the number of maps for which some choice of scales puts that fraction in $S$ is
$$
                    \ll_d \frac{s^6}{\lambda^{12}\max(m,n)}.           \tag{1}
$$
Since $24a<\xi$, this suffices for the claim, including the fixed constants for large enough $p$.

### Recovering the row scales from two points

Fix three ordered distinct rows. Let $\ell_i(z)=\det[\widetilde x_i,z]$ be linear forms on a two-dimensional vector space. Any two are independent. There are unique $b,c\ne0$ such that $\ell_1=b\ell_2+c\ell_3$. After scaling the three rows by $u_1,u_2,u_3$, the projective triples
$$
            [u_1\ell_1(z):u_2\ell_2(z):u_3\ell_3(z)]
$$
range bijectively over a projective line. In the chart with first coordinate one, the line has equation
$$
          A X+B Y=1,\qquad A=bu_1/u_2,\quad B=cu_1/u_3 .
$$
Consequently the line determines the row scales up to common scalar, and a point on it determines the original label $z$.

Column scaling can put the three entries in $S$ precisely at the points
$$
          \mathcal P=\{(v/u,w/u):u,v,w\in S\}
$$
on that line. Let $t_L=|\mathcal P\cap L|$. Two distinct points determine at most one normalized line, so
$$
                 \sum_L t_L(t_L-1)\le|\mathcal P|^2\le s^6.            \tag{2}
$$
This bound avoids a separate factor for all possible scale choices.

### Counting the successful triples

For each map counted in (1) fix successful scales. Among the columns, the total number of incidences with ordered distinct triples of changed entries is $\gg\lambda^3m^3 n$. Indeed, columns of degree at least $\lambda m/2$ carry at least $\lambda mn/2$ edges, and $\lambda m$ grows polynomially. Thus $\gg\lambda^3 m^3$ triples of rows have at least $\mu n$ successful columns, for $\mu=c_0\lambda^3$ with a sufficiently small absolute $c_0>0$.

Fix such a triple and a line $L$. Its $t_L$ labels form a prescribed target set. At least $\mu n$ images from $Y$ must belong to that set. If this occurs, $t_L\ge\mu n$ by injectivity. We have $\mu n\to\infty$ and $t_L\le s^3\le\sqrt p$. By [the incidence bound (2)](paley-projective-surfaces.md#incidences-and-exceptional-pairs) the number $R$ of such maps satisfies
$$
 \mu nR\ll_d (nt_L R)^{2/3}+nt_L+R+nt_L R/p.
$$
Infinite inputs or outputs cost at most two per map. Absorb the last two terms, obtaining
$$
                     R\ll_d t_L^2/(\mu^3 n)+t_L/\mu
                          \ll_d t_L^2/(\mu^3 n).
$$
Summing over eligible lines costs $O_d(s^6/(\mu^3 n))$ by (2), since $\mu n\ge2$. Sum over triples and divide by their guaranteed multiplicity to get $O_d(s^6/(\lambda^{12}n))$. For the reverse direction use $T^{-1}$, which obeys the adjugate substitution on the surface. In the determinant arguments the common determinant multiplier, sign, and all changes of lifts can be absorbed into the free row and column scales **before** applying $\psi$. This gives the denominator $m$ and proves (1).

## Three stable pencil estimates

Write $f_t(a)=P_0(a)/D(a)+tP_1(a)/D(a)$, $f_\infty=P_1/D$ as in [the prescribed pencil](paley-prescribed-pencils.md). Assume $s\le\sqrt p$. For a source of $m$ sites put
$$
           d_{t,y}=m^{-1}\#\{a:f_t(a)-y\in S\}.
$$
For every integer $h\ge2$,
$$
          \sum_{t\in\mathbb P^1,\,y\in\mathbb F_p}d_{t,y}^h
               \le s^2+s+ps(2/m)^{h-1}.                              \tag{3}
$$
Sample $h$ independent sites. If two slopes $P_1(a)/D(a)$ differ, prescribing their two errors in $S$ determines $t,y$ uniquely for finite $t$. All slopes coincide with probability at most $(2/m)^{h-1}$ by the fiber bound. Then even the first error limits the choices to $ps$. At infinity use $\sum_y d_{\infty,y}=s$.

**Fixed rows.** With any bounded weights, changing the output character alters a normalized response by at most $2d_{t,y}$. Apply (3) with $h=2k$. This preserves the order $O_k(1+pm^{-k})$ of the sum of the normalized $2k$ powers over $t,y$ divided by $p$, for fixed source weights.

**Adaptive Gram estimate.** Fix $t$ and denote the original columns by $c_y$, adding the constant column at infinity. Work with uniform probability on the $m$ source rows. Write $V=\sum_{y\ne z}|\langle c_y,c_z\rangle|^{2r}$, $H_t=\sum_y d_{t,y}^r$ for $r\ge2$, assigning zero change to the constant column. For any vector $w$,
$$
      \sum_z|\langle w,c_z\rangle|^{2r}
                \le(1+\sqrt V)\|w\|^{2r}.
$$
Indeed the Gram matrix of the tensor powers $c_z^{\otimes r}$ has diagonal bounded by one and off-diagonal Frobenius norm $\sqrt V$. Apply the analysis operator to $w^{\otimes r}$. Each change $\Delta_y$ has $\|\Delta_y\|^2\le4d_{t,y}$. Expanding the two changed columns, the terms with one change cost $O_r((1+\sqrt V)H_t)$ in the sum of powers. For the term with both changed, Cauchy gives $O_r(H_t^2)$. Thus the new moment is $O_r(1+V+H_t^2)$. Since $H_t\le s$, (3) gives
$$
 \mathbb E_t H_t^2\ll_r s^3/p+s^2/p+s^2m^{1-r}
                      \ll_r \sqrt p+p^2m^{-r}.
$$
This proves stability of the averaged Gram estimate.

**Polynomial source rules.** Use $\psi(Q_a(t))$ in place of $\chi(Q_a(t))$ as well, for prescribed polynomials of degree at most $d$. Absorb constant polynomials into the fixed coefficients. Change the output character last, using (3). For the change of the nonconstant source factors alone let $\rho_t$ denote the fraction of affected rows. Root counting gives $\sum_t\rho_t\le ds$. With weights supported on these rows and bounded by two, the genuine normalized responses have sum of $2k$ powers over $y$ at most
$$
                   O_k(pm^{-k}+\sqrt p\,\rho_t^{2k}).
$$
This follows by expanding the moment, pairing all-even image tuples using the fiber bound, and applying the complete character estimate to every remaining tuple. Averaging over finite $t$ costs $O_k(pm^{-k}+ds/\sqrt p)$. The order $O_k(1+d+pm^{-k})$ in (6) of the pencil note therefore survives.

## Maximal folded lists

Let $n=\lceil p^\gamma\rceil$ with $0<\gamma<1/12$, take any $u\ge n$ with $(13n+12)u<p$, and choose any $n$-set $W\subseteq[1,u]$. Change $\chi$ to $+1$ on $W+W$, and impose $\psi(-z)=\chi(-1)\psi(z)$ on the opposite sums. There is no conflict by the size of $u$. The support of the changes has size at most $2n^2$, so $s^6\le p$ for all sufficiently large $p$. For intervals $W=[1,n]$ the smaller bound $s\le4n$ even permits $\gamma<1/6$.

Start the scalar list construction with $D_\psi=\{z\in[1,2u]:\psi(z)=1\}$ and pad as in the [root replacement proof](paley-folded-list.md#the-line-and-its-list). That proof works for **any** initial set. On this genuine Reed–Solomon grid of dimension $k=4u$, every folded scalar $x\in W$ has
$$
               L_W^\psi(x)=\#\{y\in W:x+y\in D_\psi\}=n.
$$
Each message has exactly $k+1$ agreements. Meanwhile $\psi(x-y)=1$ on $W\times(-W)$. Thus all three pencil bounds and the projective surface bound with adaptive scales permit maximal lists and discrepancy one.

Multiplicativity is lost whenever a sign changes. The only nontrivial multiplicative sign on the cyclic group $\mathbb F_p^\times$ is $\chi$, and a change on $o(p)$ entries cannot give the trivial one. To guarantee a change even if the chosen sums were all squares one can flip another opposite pair outside them. The estimates concern the numerical conclusions of the averaging arguments. Their geometric and multiplicative inputs for the true character remain available.

Lean verifies [line recovery and (2)](../../../ArkLib/Research/ProximityGap/Frontier/PaleySparseScales.lean). The [finite probe](../../../scripts/probes/probe_paley_sparse_scales.py) counts the pairs on 528 alphabets at primes 5 through 13 and enumerates all supports of size $k+1$ on two modified grids. The stability estimates are written proofs.
