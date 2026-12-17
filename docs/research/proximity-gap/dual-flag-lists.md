# Dual flags and a list bound in dimension 24

At half rate on any injective grid of length $2^{30}$, a list exceeding the BLS scalar budget at **549,320,000 agreements** must have packed affine dimension at least **25**. This gives safety through **524,421,824 errors inside each 24-flat**, improving the [previous bound](weighted-plane-lists.md#statement) by 121,955 errors. The unrestricted threshold remains open. This is a written proof with an [exact arithmetic verifier](../../../scripts/probes/probe_dual_flag_lists.py).

Use characteristic zero or greater than $10^{15}$ and put
$$
 D=2^{29}-1,\quad N=2^{30}-D,\quad A=549320000,\quad g=A-D=12449089,
 \qquad B=154095187621958656428822154526901524485.
$$
Here $B$ is the BLS scalar prime divided by $2^{128}$ and rounded down. We count distinct polynomials of degree at most $D$ with at least $A$ hits on the same word. For positive finite interleaving width pack the rows and center by successive powers of an indeterminate, taking dimension over the resulting rational function field. This preserves distinctness and hits. We may extend the field to make it infinite. Lists are finite since any $D+1$ hits determine the polynomial.

## From a plane to weighted points

On a positive-dimensional affine flat remove the $c$ sites constant across it, including constant misses. Differences vanish there, so $E=D-c\ge0$. Each of the remaining $N+E$ sites cuts out a proper affine hyperplane of hits, and each listed member hits at least $g+E$ of them. The ratio $I(E)=(N+E)/(g+E)$ decreases in $E$. Counting hits on a line gives at most $\lfloor N/g\rfloor=43$ listed members.

On a plane $E\ge1$ by division of the direction space by the common linear factors. Choose coordinates $(u,v)$ making the finitely many hit lines graphs $v=xu-y$. Dualize each distinct hit line to the point $P=(x,y)$ with weight $w_P$ equal to its site count divided by $E$. Any two distinct members on the hit line agree at those sites and the $c$ removed sites, so $w_P\le1$. Each listed message gives a distinct dual graph line $y=ux-v$. For $E$ in a block $[a,b]$ with $a>0$ we therefore have
$$
 \sum_P w_P\le L=(N+a)/a,\qquad
 \sum_{P\in l} w_P\ge r=(g+b)/b
$$
on every such line $l$. We may select any $M$ of the lines when testing whether the plane population can reach $M$.

## A weighted incidence lemma

Consider $M$ distinct graph lines and weighted points as above. A flag consists of a point and a line through it. Use integer degrees $d\ge5$, $e\ge2$, with $d$ below the characteristic in positive characteristic. Define
$$
 q=(d+1)/r,\qquad m=\lfloor q\rfloor,\qquad
 C(q)=m(2e+m+1)/2+(q-m)(e+m+1).
$$
The configuration is impossible if, for some real $x_*$ and $s=2x_*-e-1$,
$$
 \frac{(d+1)(e+1)(d+e+2)}2>L C(q),\qquad
 0<s\le\frac{d(2e-1)-2e}{e^2},\qquad
 sMr-x_*^2 L>2(d-1)M.                                      \tag{1}
$$

### A nonzero polynomial by averaging the order of the lines

Use polynomials in $x,y,z,b'$ of total degree at most $d$ in $(x,y)$ and at most $e$ in $(z,b')$, modulo $y=zx+b'$. The image has dimension $(d+1)(e+1)(d+e+2)/2$. Indeed polynomials in the kernel are multiples of $y-zx-b'$ with respective caps $d-1,e-1$ on the multiplier by additivity of both degrees. Subtract the dimensions. Restriction to a lifted line fixes its slope $z$ and intercept $b'$ and leaves degree at most $d$ in $x$.

Impose identical vanishing on the lifted lines in uniformly random order. At $P=(x_P,y_P)$ the pencil substitution is
$$
 (x,y,z,b')=(x_P+T,y_P+zT,z,y_P-zx_P).
$$
The coefficient at $T^j$ has degree at most $e+j$ in $z$. If $K_P$ lines through $P$ have already been imposed, this coefficient has their distinct slopes as roots. Thus the new restriction on $l$ already vanishes at each $P\in l$ to order at least $Y_P=(K_P-e)_+$, where $u_+=\max(u,0)$. Distinct points on $l$ have distinct abscissae.

For each line separately choose $0\le v_{lP}\le w_P$ summing to $r$ over its points. The increase in rank is at most
$$
 (d+1-\sum_{P\in l}Y_P)_+
 \le r\left(q-\sum_{P\in l}(v_{lP}/r)Y_P\right)_+
 \le \sum_{P\in l}v_{lP}(q-Y_P)_+ .
$$
The last inequality is Jensen's inequality. If $h_P$ chosen lines pass through $P$, the position of $l$ among them makes $K_P$ uniform on $0,\ldots,h_P-1$. Summing $(q-(K-e)_+)_+$ over all nonnegative integers $K$ gives $C(q)$. Hence each expectation is at most $C(q)/h_P$. Sum over incidences, using $\sum_{l\ni P}v_{lP}\le h_Pw_P$. The simultaneous restriction rank is independent of the order and at most $LC(q)$. The first inequality in (1) yields a nonzero flag polynomial $Q$ vanishing on every lifted line.

### A Wronskian on each line

Fix a line $l$ of slope $z_l$ and intercept $b_l$. Expand $Q$ using the independent coordinates $x,U,W$ given by
$$
 z=z_l+U,\qquad y=z_l x+b_l+W,\qquad b'=b_l+W-xU.
$$
Let $H_l(x,U,W)$ be the lowest nonzero homogeneous part in $(U,W)$ of degree $\alpha=\alpha_l\ge1$. Put $m_0=(\alpha-e)_+$ and $a_0=\alpha-m_0$. At fixed $W$ the $U$-degree is at most $e$, so $W^{m_0}$ divides $H_l$. The polynomial
$$
 F_l(x,t)=H_l(x,1,x-t)/(x-t)^{m_0}
$$
is nonzero by homogeneity and has $t$-degree at most $a_0$. Its $x$-degree is at most $d-m_0$. Indeed before division this is the coefficient at $U^\alpha$ after setting $W=(x-t)U$, where $b'=b_l-tU$ is independent of $x$.

Call an incidence exceptional if $F_l(x,x_P)$ is identically zero. If $b_l^*$ incidences are exceptional, the corresponding distinct factors $t-x_P$ divide $F_l$. Thus the span of $F_l(x,t)$ as $t$ varies has dimension $1\le k\le a_0+1-b_l^*$ by expanding the quotient in $t$.

At any point with a nonexceptional incidence the pencil polynomial is nonzero. Write $\lambda_P$ for its order in $T$. Its first nonzero coefficient has multiplicity at least $\alpha_{l'}$ at the slope of every incident line $l'$, since there $W=T U$. Therefore
$$
 \lambda_P\ge\sum_{l'\ni P}\alpha_{l'}-e .
$$
At a nonexceptional incidence the coefficient at $U^\alpha$ on this pencil is $T^{m_0}F_l(x_P+T,x_P)$. Hence $F_l(x,x_P)$ vanishes at $x_P$ to order at least $\lambda_P-m_0$.

Take the ordinary Wronskian of a basis of the span in $x$. A basis of distinct degrees has nonzero leading determinant by the Vandermonde formula and the characteristic bound. Summing the largest possible distinct degrees and subtracting $0+\cdots+(k-1)$ gives degree at most $k(d-m_0-k+1)$. At each nonexceptional incidence choose a basis containing $F_l(x,x_P)$. This changes the Wronskian by a nonzero scalar. Its corresponding column gives order at least $(\lambda_P-m_0-k+1)_+\ge(\lambda_P-\alpha)_+$. Thus
$$
 \sum_{P\in l\ \mathrm{nonexceptional}}(\lambda_P/\alpha_l-1)_+
 \le k(d-m_0-k+1)/\alpha_l .
$$

Charge each nonexceptional incidence its summand and each exceptional incidence $s$. Every line costs at most $2(d-1)$. With no exceptions this follows from $k\le\alpha+1$ for $k\ge2$, and directly for $k=1$. With $b=b_l^*\ge1$ we have $k/\alpha\le(a_0+1-b)/a_0\le(e+1-b)/e$. The cost is at most $d(e+1-b)/e+bs$. This affine expression is bounded by $2(d-1)$ at both $b=0$ and $b=e$ by (1).

At a point with $u$ nonexceptional incidences their charges sum to at least $u(u-e-1)$. For $u>0$ use the bound on $\lambda_P$, the inequality $(\sum\alpha_l)(\sum1/\alpha_l)\ge u^2$ on these incidences and $\sum1/\alpha_l\le u$. Since $(u-x_*)^2\ge0$, adding the exceptional charges gives at least $s h_P-x_*^2$. The charges are nonnegative and $w_P\le1$, so their total is at least
$$
 \sum_P w_P(s h_P-x_*^2)\ge sMr-x_*^2L .
$$
This contradicts (1), proving the lemma.

## Propagating the bounds

Use the [general variety section argument](weighted-plane-lists.md#3-sections-of-arbitrary-varieties) and [Taylor factors](weighted-plane-lists.md#4-constructing-taylor-sections) with the present $g$. The verifier imports only the parameters, constants and simplex calculation from the [earlier verifier](../../../scripts/probes/probe_weighted_plane_lists.py). It recomputes the breakpoints. Starting with $B_0=1$, in dimensions $i=1,\ldots,4$ choose $t_i$ with
$$
 0<J(t_i)\le I(t_i)B_{i-1},\qquad
 J(E)=\frac{(N+E)g}{g^2-(N-2g)E},\qquad B_i=I(t_i)B_{i-1}.
$$
Use Johnson up to the breakpoint and incidence above it. For $5\le i\le24$ check the increasing Taylor factor $P_i$ has positive denominator at $t_i$ and $P_i(t_i)<I(t_i)$. On a block $[a_j,b_j]$ the [general bound](weighted-plane-lists.md#5-returning-to-dimension-24) is $B_4$ multiplied for each $5\le h\le i$ by $P_h(b_j)$ if $b_j<t_h$, and by $I(t_h)$ otherwise. Each factor rounds upward to a multiple of $10^{-9}$. The product may be floored for a degree-one flat.

Set $T_{24}(j)=B$ on every block. Work backwards from dimension 24 through 3. Where the general bound already gives $T_i(j)$ or better, no child constraint is needed. Otherwise require every child in dimension $i-1$ to have at most
$$
 \left\lfloor\frac{(T_i(j)+1)(g+a_j)-1}{N+a_j}\right\rfloor
$$
members. This makes the parent population strictly less than $T_i(j)+1$ by counting nonconstant hits. In dimensions 3 and 4 always require this constraint. A child has no larger residual degree, so $T_{i-1}(k)$ is the minimum of $B$ and these requirements over all $j\ge k$. Proving the plane targets now proves the result by induction.

Run `python3 -B scripts/probes/probe_dual_flag_lists.py`. The 2,001 consecutive blocks cover $0$ through $D$. Of these, 623 pass by $43I(a)$ and 285 by $J(b)$ with positive denominator. For each remaining block test (1) at $M=T_2(j)+1$, choosing
$$
 x_*=\min\left(Mr/L,\ \frac{e+1}{2}+\frac{d(2e-1)-2e}{2e^2}\right).
$$
The verifier checks strict inequalities using integers and fractions. It finds certificates on 340, 154, 177, 342 and 80 blocks at $e=2,3,4,5,6$ respectively, with largest $d=191$. Smaller flats can be enlarged to dimension 24. This argument leaves higher-dimensional lists open.
