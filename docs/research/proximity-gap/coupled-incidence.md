# Sharing the degree budget between deleted and surviving factors

A polynomial factor can cost twice in a list bound. We count solutions on factors removed during interpolation and then count solutions on the small product left at the end. Using the entire original degree allowance for the first count leaves room for combinations of degrees no polynomial can realize. Instead, fix the degrees left at the end and subtract both of them before estimating the first count. A second saving comes from counting the actual coordinate planes that can carry independent interpolation conditions. These two changes can be used together.

Let $P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513$, let $n=2^{30}$, and let $k=n/r$, where $r\in\{2,4,8,16\}$. On every injective length-$n$ grid over a prime field $\mathbb F_p$ with $p\ge P_{\rm BLS}$, at every positive interleaving width, every ball with at least $A$ joint agreements has at most $\lfloor p/2^{128}\rfloor$ codewords at the following values.

| Rate | Agreements $A$ | Safe errors $n-A$ | First failure at least |
|---|---:|---:|---:|
| $1/2$ | 724,493,539 | 349,248,285 | 349,248,286 |
| $1/4$ | 476,146,021 | 597,595,803 | 597,595,804 |
| $1/8$ | 313,667,735 | 760,074,089 | 760,074,090 |
| $1/16$ | 207,683,305 | 866,058,519 | 866,058,520 |

These are written-proof bounds with exact arithmetic certificates. The [Lean checks](../../../ArkLib/Research/ProximityGap/Frontier/CoupledIncidence.lean) recompute the charge at each supplied maximizing cell and verify budget and interpolation inequalities on supplied numerical inputs. The geometry, rank estimates and maximization remain outside Lean. These bounds leave the exact first failures open. The [cubic construction](new-quotient.md) concerns the opposite endpoint and is unchanged.

The primary interpolation/compression theorem and its off-factor estimate are inputs from [the codimension-two argument](codimension-two-jets.md) and [cross-order accounting](cross-order-lists.md#a-bound-off-the-exceptional-regular-solutions). We give their precise numerical interface below. The new rank and coupled-counting arguments are proved here. The assertion about the whole list uses those earlier inputs.

## 1. Fields, degrees, and the primary input

Pack the interleaving rows as coefficients of an indeterminate over $\mathbb F_p$. This embeds the messages into polynomials over a field $F$ of characteristic $p$, preserving distinctness and joint agreements. Set
$$
D_0=k-1,\qquad \delta=A-D_0,\qquad B=kn/A,\qquad K=F(X).
$$
All degrees of equations below mean degrees over $K$ in the jet variables, unless an $X$ degree is explicitly present. For $Q\in F[X,Y_0,\ldots,Y_4]$ write
$$
d(Q)=\deg_Y Q,\quad w(Q)=\deg_{(0,1,2,3,4)}Q,\quad q(Q)=\deg_{Y_4}Q,
$$
and
$$
\Delta_*(Q)=\max_{X^xY^\alpha\text{ in }Q}\left(x+D_0|\alpha|-\sum_{i=0}^4i\alpha_i\right).
$$
Each degree is additive on nonzero products. The weights in $\Delta_*$ are positive. Substitution of the Hasse jet of a polynomial of degree below $k$ has degree at most $\Delta_*(Q)$.

For primary parameters $(m_4,W_4,v_4,l,b)$, the earlier primary theorem supplies a finite collection of distinct primitive irreducible factors $H$ involving $Y_4$ such that
$$
\sum_H d(H)\le d_0:=\lfloor v_4/l\rfloor,\qquad
\sum_H w(H)\le w_0:=\lfloor W_4/l\rfloor.                 \tag{1}
$$
Every remaining word solves one of these factors, regularly on every such factor it solves. All other words, including singular solutions, cost at most $C_{\rm off}$ below. The factors' $l$th powers divide the primary equations. This is the reason for both budgets in (1).

Here is an explicit specification of the inherited cost. Put
$$
\begin{gathered}
J=10v_4+bW_4,\quad \omega=10+4b,\quad
\mathcal M=\prod_{i=0}^4(10+ib),\quad
U=\lceil2J/l\rceil,\quad V=\lfloor2v_4/l\rfloor,\\
D'=\omega+k(b+2J),\quad R'=\omega+k(b+2U),\quad
E'=\omega+k(b+U),\quad C'=E'^2(E'+3k(U+b)),\\
Z'=J^3(D'^2+JD'+J^2)
 +U^2\bigl(C'+U(R'^2+UR'+U^2)\bigr)
 +\omega(UC'+VU^2R'^2)+\mathcal M V(V+1)(2kV)^2.
\end{gathered}
$$
Then
$$
C_{\rm off}=\frac{2Z'}{\mathcal M}(n/A)^3.                \tag{2}
$$
The primary rank interface is
$$
D_0v_4<L_4,\quad L_4Z_4-D_0P_4>nR_4+L_4,\quad
L_4+(l-1)\delta\le m_4A.                                 \tag{3}
$$
The earlier theorem also requires $k\ge6$, $4\le l\le m_4$, $l^3\le108(l-3)^2$, $b\ge10$, $V\ge2$, and its characteristic bounds. All the degrees, jet indices, pole orders and power-map degrees in these certificates are below $p$. Thus factorials, binomial multipliers and the interpolation Vandermondes used here are nonzero. One may impose the stronger sufficient inequalities appearing in the [existing verifier](../../../scripts/probes/fourth_order_lists/filtered_incidence.py).

## 2. A full-tail rank bound

Consider a positive row block in the [Taylor-band reduction](telescoping-quotient.md#initial-rank-in-the-auxiliary-space). Its parameters are $t,y,W,c$ and $M=m+y-t$, with $1\le y,M\le W$. Its evaluation points are
$$
\mathcal P=\{t\ge x_1\ge x_2\ge x_3\ge x_4\ge0:
 M\le x_1+x_2+x_3+x_4\le W,\ x_4\le c\}.                 \tag{4}
$$
The integer coordinates are interpreted in the coefficient field. Their ranges are smaller than its characteristic.

Put
$$
z=W+1-M,\quad Q=\min(z,c+1),\quad D_R=z+c.
$$
The [band and rectangle reductions](separate-degrees.md#the-rectangle-in-two-coordinates) give the spanning monomials $x_1^ix_2^jx_3^ax_4^r$ satisfying
$$
\begin{split}
i+2j+3a+4r&<y,\\
i+j+a+r&\le t,\\
4i+3j+2a+r&\le4t-M,\\
r<Q,\qquad a+2r&<D_R.                                  \tag{5}
\end{split}
$$
Here is the algebra behind these reductions. Falling-factorial products in $t-x_1,x_1-x_2,x_2-x_3,x_3-x_4$ give leading monomials with the indicated total-degree and reversed-weight exclusions. The interval polynomials for $x_4$ and $\sum x_i$ give the last-variable exclusion. For the last two coordinates, set $S=\sum x_i$ and $R=x_4$. Their evaluations lie in a rectangle of side cardinalities $z,c+1$. Reducing by the monic interval polynomials gives $S^uR^v$, $u<z,v\le c$. In each ordinary degree $e$, the corresponding basis can be expressed in $(S-R)^{e-v}R^v$ for $0\le v\le\min(e,z-1,c,z-1+c-e)$ using the falling-factorial Vandermonde on distinct exponents. Assigning weights $3,4$ gives the exclusion $a+2r<D_R$. These reductions strictly lower derivative weight. Repetition terminates and proves the spanning assertion. They need not preserve every other inequality at an intermediate step.

The following argument is an additional dependence among the retained columns. It therefore can be added to proved disjoint monomial omissions, but cannot be added to another plane saving on the same columns.

Every point in (4) satisfies
$$
a_0\le x_1\le b_0,\qquad
a_0=\max(\lceil M/4\rceil,\lceil(M-c)/3\rceil),\quad
b_0=\min(t,W).                                           \tag{6}
$$
Indeed $\sum x_i\le\min(4x_1,3x_1+c)$ and $x_1\le\sum x_i$. Write $S_0=(b_0-a_0+1)_+$. If $M>4t$ the band is empty.

Choose $0\le s\le\min(S_0,y)$ and put $R_0=y-s$. For every retained monomial with $i\ge s$, replace $x_1^i$ by
$$
x_1^{i-s}\prod_{u\in E}(x_1-u),                         \tag{7}
$$
where $E$ is any set of $s$ plane coordinates from (6). All lower powers of $x_1$ satisfy (5), so (7), applied to the whole retained family, is a unit triangular change of basis. The changed tail columns vanish on those $s$ planes.

For weights $\boldsymbol\lambda$ let $F_{\boldsymbol\lambda}(L)$ count nonnegative tuples of strict weighted sum below $L$, with value zero for $L\le0$. Let $K_{\boldsymbol\lambda}(L)$ be the same count restricted by $r<Q$ and $a+2r<D_R$. When $\beta=2\lambda_a-\lambda_r>0$,
$$
\begin{split}
K_{\boldsymbol\lambda}(L)
={}&F_{\boldsymbol\lambda}(L)-F_{\boldsymbol\lambda}(L-\lambda_rQ)\\
 &-F_{(\lambda_i,\lambda_j,\lambda_a,\beta)}
      (L-\lambda_aD_R+\beta(Q-1))\\
 &+F_{(\lambda_i,\lambda_j,\lambda_a,\beta)}
      (L-\lambda_aD_R-\beta).                             \tag{8}
\end{split}
$$
For three variables omit the $i$ coordinate. To prove (8), remove $r\ge Q$, then set $a'=a+2r-D_R$ and $r'=Q-1-r$ on the remaining forbidden tuples. The inverse has $a\ge0$ because $D_R\ge2(Q-1)$. This is an exact bijection, including the strict boundaries.

Before the two inequalities in the middle of (5), the tail has $K_{1234}(R_0)$ columns. Its total-degree violations inject into $K_{1123}(y-t-1)$ by
$$
e=i+j+a+r-t-1,
$$
since $e+j+2a+3r<y-t-1$. Its reversed-weight violations inject into $K_{4,5,10,15}(4y-4-4t+M)$ by
$$
\ell=y-1-i-2j-3a-4r,
$$
since the violation is exactly $4\ell+5j+10a+15r<4y-4-4t+M$. The restrictions on $a,r$ are unchanged. Consequently the number of retained tail columns is at least
$$
H=K_{1234}(R_0)-K_{1123}(y-t-1)
                 -K_{4,5,10,15}(4y-4-4t+M).              \tag{9}
$$
These penalty sets include violations outside the tail and may count a common violation twice. Both effects decrease $H$, which is the required direction. No assertion that the penalties are disjoint is made.

On a surviving plane the changed columns have span dimension at most
$$
T=K_{234}(R_0).                                         \tag{10}
$$
The reason is that their triples $(j,a,r)$ have $2j+3a+4r<R_0$ and the same rectangle restrictions. For any grouping $I$ of surviving planes, their restriction rank is therefore at most
$$
\min\left(\sum_{x\in I}N_x,\ |I|T\right),                \tag{11}
$$
where $N_x=|\mathcal P\cap\{x_1=x\}|$. Subtract the sum of (11) from (9), take its positive part, and then take the maximum with any existing plane saving. This is a rigorous additional rank reduction. In particular the separate plane savings must be combined by a maximum, not a sum.

### Exact plane populations and interval sums

Let $G(v)=F_{123}(v)$ and
$$
C(x,v)=\sum_{J\subseteq\{1,2,3\}}(-1)^{|J|}
G\left(v-|J|x-\sum_{j\in J}j\right),\qquad C(x,v)=0\ (x<0).
$$
Set $C_c(x,v)=C(x,v)-C(x-c-1,v-3(c+1))$. For the planes in (6),
$$
N_x=C_c(x,W-x+1)-C_c(x,M-x).                             \tag{12}
$$
Indeed set $b=x_2-x_3$, $a=x_3-x_4$, $r=x_4$. The conditions are
$b,a,r\ge0$, $b+a+r\le x$, $r\le c$ and $M-x\le b+2a+3r\le W-x$.
The Gaussian-binomial numerator for the three-by-$x$ rectangle is
$\prod_{j=1}^3(1-z^{x+j})$. Expansion gives $C$. Removing $r\ge c+1$ gives $C_c$ and proves (12).

For $h=1,2,3,4$, precompute $P_h(v)=\sum_{j\ge0}G(v-jh)$. Then
$$
\sum_{L\le x<U}G(C-hx)=P_h(C-hL)-P_h(C-hU).               \tag{13}
$$
Every term of (12) is of this form. In the cap-subtracted terms one must first intersect the interval with $x\ge c+1$. Using the Gaussian formula for a negative rectangle width would be invalid. Equations (12)–(13) compute exact interval populations without a monotonicity assumption.

One legitimate implementation kills all middle planes, retains a lower and an upper interval, and splits each into two groups for (11). Any deterministic choices give valid bounds. Applying the improvement only on a prescribed congruence class of blocks and retaining the old bound elsewhere also gives a complete bound. The bound accounts for all blocks.

## 3. Quotient cancellation with the improved rank

Take auxiliary caps $(m,W,v,c)$, possibly with $v$ truncated to $\lfloor mA/D_0\rfloor$. Let $Z,P,U$ be its jet count, total-degree moment and derivative-weight moment. The local rank is computed on spaces allowing all powers of $X$, so restricting the global $X$ cutoff does not invalidate it. The initial source surplus is
$$
\Sigma=mAZ-D_0P+U-nR,                                   \tag{14}
$$
where $R$ is any valid initial per-site rank bound, including Section 2. The source expression is exact when $D_0v\le mA$.

For a squarefree remaining product $G$ of degrees $(d,w,q)$, let $g_a$ be its order under
$$
X=a+T,\quad Y_0=y_a+TU_0,\quad Y_j=U_{j-1}+TU_j\quad(1\le j\le4).
$$
If a word solves exactly one remaining factor and is regular there, $G_{Y_4}(X,j_4f)\ne0$. Differentiation in $U_4$ shows order at least $g_a-1$ at a hit. Its degree is at most $\Delta_*(G)-(D_0-4)$, so for every chosen $A$-set $E$ of hits,
$$
\sum_{a\in E}g_a\le\Delta_*(G)+\gamma,\qquad
\gamma=\delta+4.                                        \tag{15}
$$

At stage $i$, reduce the caps by $i(d,w,q)$, use cutoff
$L_i=mA-i(\Delta_*(G)+\gamma)$, and local threshold $(m-ig_a)_+$. Multiplication by $G$ injects the next local image into the present one. Orders add, and the kernel condition is exactly truncation at the next threshold. If the exact local rank sum is $R_i$, the quotient conditions cost at most $R_i-R_{i+1}$. A polynomial satisfying them vanishes on each relevant word, by (15) and the strict global cutoff.

If every stage produces only global multiples of $G$, its source dimension $S_i$ obeys
$$
S_i+R_{i+1}\le R_i+B_{i+1},
$$
where $B_{i+1}$ counts multiples with cutoff $L_{i+1}+\gamma$. Primitive factor representatives and Gauss's lemma ensure that this also counts divisibility over $K$. Additivity of the support degrees gives the indicated reduced caps. Sum until the caps are empty. The unknown intermediate ranks cancel exactly. Only $nR\ge R_0$ is used. This proves the sufficient condition
$$
\Sigma>\mathcal L(d,w,q;\gamma),                          \tag{16}
$$
where
$$
\mathcal L=
\sum_{i\ge1}\ \sum_{\substack{|\alpha|\le v-id\\
\mathrm{wt}(\alpha)\le W-iw\\\alpha_4\le c-iq}}
\left[(mA+W-i(D_0d+\gamma)-D_0|\alpha|+\gamma)_+
      -(mA+W-i(D_0d+\gamma)-D_0|\alpha|)_+\right].         \tag{17}
$$
Indeed $\Delta_*(G)\ge D_0d-w$ and $\mathrm{wt}(\alpha)\le W-iw$. The function $(x+\gamma)_+-x_+$ is nondecreasing for $\gamma\ge0$. For fixed $\gamma$, (17) is nonincreasing in $d,w,q$. Thus fixed-weight boundary tests and a final higher-weight test cover the omitted degrees.

For $(q,w)=(2,8)$ and $d\le11$, the [hit/miss refinement](filtered-incidence.md#high-contact-on-the-quadratic-product) allows
$$
\gamma=\Gamma+8,\qquad
\Gamma=2\delta-n/2+\left\lfloor\sqrt{n^2-4n\delta+4}/2\right\rfloor,       \tag{18}
$$
after reserving at most $n^2$ words. Here are the details relevant to the degree coupling. Put $B_2=[Y_4^2]G$. It depends only on $X,Y_0$ and has ordinate degree at most nine. At contact $g$ the backward chart gives multiplicity at least $g-\min(2,\lfloor g/5\rfloor)$ for $B_2$. Moreover $(Y_0-y_a)^g$ divides $B_2(a,Y_0)$. In the forward chart's invariant block of weight eight, lowest terms with minimal $Y_0$ exponent have distinct free-variable monomials and cannot cancel. Thus if $g\ge10$, $B_2(a,Y_0)=0$ identically. Let $\mathcal H$ denote these sites.

At most nine polynomial words solve $B_2(X,f)=0$ identically, by the root bound over $F(X)$. For any other word and any chosen $A$-set $E$ of hits, the degree of $B_2(X,f)$ is at most $\Delta_*(G)-2D_0+8$. Count its multiplicities at hits and at the missed sites of $\mathcal H$ to obtain
$$
\sum_{a\in E}g_a\le\Delta_*(G)+8+A-2D_0
                  +|E\cap\mathcal H|-|\mathcal H\setminus E|.
$$
If $n^2$ words violated the desired contact bound, discard the at most nine roots. For the remaining $L\ge n^2-9\ge n\delta$ words let $p_a$ be the frequency of $a$ in their chosen hit sets. Distinct words have at most $D_0$ common hits, so
$$
\sum_a p_a=A,\qquad \sum_a p_a^2\le D_0+\delta/L\le D_0+1/n.
$$
Consequently
$$
\sum_{a\in\mathcal H}(2p_a-1)
\le A-n/2+\sum_a|p_a-1/2|
\le A-n/2+\sqrt{n^2/4-n\delta+1}.
$$
The first inequality chooses only positive summands. The second is Cauchy--Schwarz. Averaging the preceding multiplicity bound gives contact strictly below $\Delta_*(G)+\Gamma+9$, contradicting integral contact at least that large for every selected word. This proves the claimed exceptional allowance. Degree twelve must be tested separately with (15). The refined allowance does not extend to it. Reserving $(1+w_0)n^2$ in total safely covers all such deletions.

Whenever (16) holds, the resulting polynomial $Q$ is not divisible by $G$, so it omits some irreducible factor $H$. Charge words solving $H$ and no other factor still present, then delete $H$. Words solving several factors remain until only one of their factors is left. This induction justifies (15) without applying it at an intersection, where the derivative of the product could vanish. It also proves coverage of the entire exceptional regular list.

## 4. Filtered incidence and actual equation degrees

For nonnegative grading weights, use the filtration spanned by monomials satisfying simultaneous linear caps $r\boldsymbol a$. Its graded Rees algebra is finitely generated. Its exponent semigroup is the set of lattice points of a rational polyhedral cone. Its image on an affine variety $X$ is also finitely generated. If $\dim X=s$, define
$$
e_{\boldsymbol a}(X)=s!\lim_{r\to\infty}H_X(r)/r^s.
$$
Comparison with ordinary degree gives growth $r^s$. Hilbert–Serre and monotonicity give existence of the displayed limit even when the Hilbert function is only eventually quasipolynomial.

If $f$ belongs to filtration level $h$ and cuts an irreducible $X$ properly, multiplication by $f$ gives
$$
H_{X\cap V(f)}(r)\le H_X(r)-H_X(r-h).
$$
Summing over $r\le R$ and comparing leading coefficients proves
$e(X\cap V(f))\le h e(X)$. Use the reduced cut and sum its components. Passing to a reduced ring can only lower the Hilbert function. This argument does not assume generation in degree one.

Suppose an open chart maps regularly with finite fibres to degree-below-$k$ polynomials, retains its initial Taylor coordinates, and every affine condition on the first $r$ Taylor coefficients has a cleared equation in filtration level $r$. If $a$ evaluations are identical on a positive-dimensional component, then $a<k$. The first $k-a$ Taylor coefficients together with those evaluations determine the polynomial. Their common kernel would have at least $k$ zeros counted with multiplicity. Each remaining evaluation is consequently a proper cut of filtration degree at most $k-a$. Incidence induction gives at most
$$
e(X)B^{\dim X}                                           \tag{19}
$$
listed points, since $(k-a)(n-a)/(A-a)\le kn/A$. A transcendental Taylor centre avoids all evaluation sites. Restriction to smaller components preserves the chart hypotheses.

For the two caps of total degree and derivative weight, let
$$
V_j(E,F)=\frac1{j!}\left((j+1)EF^j-H_jF^{j+1}
-\sum_{i=1}^j\frac{(-1)^i}{i}\binom ji(F-iE)_+^{j+1}\right),\quad
H_j=\sum_{i=1}^j1/i.
$$
This is $(j+1)!$ times the leading coefficient of the monomial count on $c_0,\ldots,c_j$. For at most two coprime initial equations with actual degree directions $e_\nu=(a_\nu,b_\nu)$, the filtered degree is bounded by
$$
\Phi_j(E,F;e_1,\ldots,e_h)=
\frac{(j+1-h)!}{(j+1)!}
\prod_\nu(a_\nu\partial_E+b_\nu\partial_F)V_j(E,F).        \tag{20}
$$
To justify the direction of this inequality, bounded multiples of an equation have exactly the support shifted by its actual degrees. For two coprime equations the two spaces of multiples intersect in the bounded multiples of their product. Their inclusion-exclusion dimension is therefore a lower bound on the ideal portion, hence an upper bound on the quotient dimension. The Gaussian-binomial generating function gives (20). Nontrivial roots of unity contribute only $O(r^{\lfloor j/2\rfloor})$, below the degree retained here. Finite differences of the polynomial part give (20), including walls by the differentiability of the truncated powers.

One cannot replace actual equation degrees by upper caps inside this finite-difference argument without a separate positivity argument. Nor can one assume this filtration is generated in level one. For $E=1,F=3,j\ge4$, the variable $c_4$ belongs to level two but is absent from all products of two level-one monomials.

## 5. The charts used for final factors

Let $H$ have actual degrees $(d,w)$, put $E=\max(1,d-1)$, $F=w-3$, and use a transcendental Taylor centre $\xi$. All regularity conditions below mean nonvanishing at $\xi$, equivalently that the restriction to the original polynomial trajectory is not identically zero as a rational function of $X$. These are open-chart conditions. A nonzero separant need not be nonzero at every evaluation site.

If $H=S Y_4-P$ is linear in $Y_4$ and $S$ omits $Y_3$, retain $c_0,\ldots,c_3$. The recurrence gives
$$
c_{4+h}=N_h/S^{h+1},\quad
\deg N_h\le1+(h+1)(d-1),\quad
\mathrm{wt}(N_h)\le4+h+(h+1)(w-4).
$$
After clearing a Taylor prefix of length $r$ to its largest denominator, its affine conditions have degree at most $(rE,rF)$. The initial four coordinates are retained and $S\ne0$, so the rational recurrence is a regular map with finite fibres. Equations (19)–(20) give multiplier $V_3(E,F)$ in units of $B^4$.

If $S$ involves $Y_3$, then $w\ge7$. The preceding direct chart is invalid in general. For example, $H=Y_3Y_4-1$ gives $c_4=1/c_3$ and $5c_5=-4/c_3^3$, already exceeding its claimed second denominator power. Retain $c_4$ on $H=0$. Now
$$
c_{4+h}=N_h/S^h,\quad
\deg N_h\le1+h(d-1),\quad
\mathrm{wt}(N_h)\le4+h(w-3),\quad
\deg_{c_4}N_h\le h+1.                                   \tag{21}
$$
For the last inequality, $S$ is independent of $c_4$. By induction a term of offset $a$ in slot $i$ contributes at most $\max(0,i+a-3)\le a+\mathbf 1_{i=4}$ to the $c_4$ degree. The offsets sum to $h$ and slot four occurs at most once. Thus every length-$r$ prefix belongs to the three-cap filtration $(rE,rF,r)$, the third cap being degree in $c_4$.

The additional condition $c_k=0$ is a proper cut on $H=0$. Here is the needed pole argument. In $K(Y_0,\ldots,Y_3)$ use
$$
\mathcal D=\partial_X+\sum_{i=0}^2(i+1)Y_{i+1}\partial_{Y_i}
             +4(P/S)\partial_{Y_3}.
$$
For an irreducible factor $V$ of $S$ depending on $Y_3$, of multiplicity $a>0$, $V_{Y_3}$ is a unit at $V$. Since $S,P$ are coprime, $P/S$ has pole order $a$. A function of pole order $h>0$ has $\partial_{Y_3}$-derivative of exact pole order $h+1$, provided $h<p$. Therefore its $\mathcal D$-derivative has exact pole order $h+a+1$. This term strictly dominates every other derivative. The required orders are below $k(d+1)<p$. Since $c_k=4!\mathcal D^{k-4}(P/S)/k!$, it is nonzero generically. Its numerator is a proper equation of filtration degree at most $k$ by (21).

The exact capped monomial count is
$$
C_j^{\rm cap}(a,b,c)=C_j(a,b)-C_j(a-c-1,b-j(c+1)).          \tag{22}
$$
The actual tridegree of $H$ in this chart is $(d,w,1)$. Apply its one finite difference in (22), then the proper $c_k$ cut. The linear multiplier is bounded by
$$
L_A(d,w)=\max\left\{V_3(E,F),\ \frac An\left[
 \frac{\partial_{d,w}V_4(E,F)}5
 -\frac{\partial_{d-1,w-4}V_4(E-1,F-4)}5\right]\right\}   \tag{23}
$$
when $w\ge7$. For $w<7$ use only the first term. A shifted count with a nonpositive scaling cap contributes zero in the required leading dimension.

For a quadratic factor, retain $c_0,\ldots,c_5$ and use the initial equations
$$
H=0,\qquad H^{[1]}=H_X+\sum_{i=0}^4(i+1)c_{i+1}H_{Y_i}=0.
$$
The second is linear in $c_5$ with nonzero coefficient $5H_{Y_4}$. Since $H$ is irreducible and separable in its last variable, the intersection is proper on $H_{Y_4}\ne0$. Proper dimension persists after field extension. The actual tridegrees are $(d,w,0)$ and $(d,w+1,1)$. To see the asserted total degree and weight, apply the jet-raising derivation to a highest-weight homogeneous part and to a highest-weight part of total degree $d$. Differentiation in the highest occurring slot introduces the next slot and cannot cancel. The characteristic exceeds these degrees.

Write $S=H_{Y_4}$. The extended recurrence is
$$
c_{4+h}=N_h/S^{h-1}\ (h\ge1),\qquad
\deg N_h\le1+(h-1)(d-1),\quad
\mathrm{wt}(N_h)\le4+h+(h-1)(w-4),\quad
\deg_{c_5}N_h\le h.                                     \tag{24}
$$
At offset $h$, remove the unknown linear term. Every positive excess $i+a-4$ is smaller than $h$ and their sum is at most $h$. The total denominator exponent is at most $h-2$. Clearing that denominator and dividing once by $S$ proves (24). The last grading follows because $S$ has no $c_5$. Initial coordinates and earlier prefixes fit the same caps. Thus the quadratic multiplier is
$$
T(d,w)=\frac1{30}\left[
 \partial_{d,w}\partial_{d,w+1}V_5(E,F)
 -\partial_{d,w}\partial_{d-1,w-4}V_5(E-1,F-5)\right].     \tag{25}
$$
This is an exact leading-term consequence of (22), not a subtraction of two arbitrary upper bounds.

A terminal product of last degree two is either one quadratic factor or two distinct linear factors. Its multiplier $M_A(d,w,2)$ is the maximum of (25) and
$$
L_A(d_1,w_1)+L_A(d-d_1,w-w_1)
$$
over all feasible integer splits, with $w_i\ge4$ and $w_i\le4d_i$. This counts intersections twice, which is harmless. Put $M_A(d,w,1)=L_A(d,w)$ and $M_A(0,0,0)=0$. Do not infer an unproved superadditivity of (25).

## 6. Couple deletion to the product that remains

Fix a possible terminal product with actual degrees $(d,w,q)$, including the empty product. The deleted factors $H_i$ then satisfy, by (1),
$$
\sum_i d(H_i)\le s=d_0-d,\qquad
\sum_i w(H_i)\le t=w_0-w.                               \tag{26}
$$
If $s<1$ or $t<4$, there is no deleted factor involving $Y_4$ and its charge is zero. Otherwise put
$$
E_s=\max(1,2(s-1)),\qquad F_t=\max(1,2t-7).
$$
Use the ordinary regular Taylor chart of $H_i$ on its proper intersection with the auxiliary $Q_i$. The recurrence with denominator exponent $2h-1$ puts all cleared length-$r$ prefixes within total-degree cap $rE_s$ and derivative-weight cap $rF_t$. This follows separately from the factor caps $\max(1,2(d(H_i)-1))$, $\max(1,2w(H_i)-7)$ and (26). The initial five coordinates are retained, and $H_{i,Y_4}\ne0$ is the regular open set. The auxiliary has actual pair at most $(v,W)$ and is coprime to $H_i$ by the deletion choice. Hence (19)–(20) bound this deletion by
$$
\Phi_4(E_s,F_t;(d(H_i),w(H_i)),(d(Q_i),w(Q_i)))B^3.
$$
For all the residual cells used here, $F_t\le E_s$. In this chamber
$$
\Phi_4(E_s,F_t;(d_i,w_i),(a,b))
=\frac{F_t^2}{24}\left[F_t(d_i b+a w_i)
                     +(3E_s-H_4F_t)w_i b\right],\qquad H_4=25/12.
$$
Its coefficients are nonnegative, since $3E_s-H_4F_t>0$. Only now may we enlarge $(a,b)$ to $(v,W)$. Summing and using (26) gives
$$
J(s,t)=\frac{F_t^2}{24}\left[F_t(sW+vt)
                      +(3E_s-H_4F_t)tW\right].           \tag{27}
$$
The auxiliary equation may change after every deletion. Its common support caps suffice.

Let $\mathcal R$ contain every terminal degree triple not eliminated by (16), together with the empty product. Include all actual degree pairs through each residual boundary, rather than only the largest pair. The complete bound is
$$
\boxed{
C_{\rm off}+C_{\rm exc}+
\max_{(d,w,q)\in\mathcal R}
\left[J(d_0-d,w_0-w)B^3+M_A(d,w,q)B^4\right].}           \tag{28}
$$
Use $C_{\rm exc}=(1+w_0)n^2$ when the high-contact test is used, and zero otherwise. The actual terminal product occurs among these cases. For that one product, (26) bounds its actual deleted factors and Section 5 bounds its actual surviving factors. Taking the maximum proves (28).

It would be invalid to subtract the degrees of whichever factor maximizes the residual multiplier from a separately maximized deletion charge. Formula (28) couples the two costs before maximizing. This is the substantive saving.

## 7. Exact production inputs and numerical conclusions

The following inputs give the first table. At quarter rate the auxiliary degree is truncated to 14,190. Using the rank bound for degree 14,191 is conservative. At sixteenth rate the auxiliary source is similarly truncated from 24,758 to 24,757, retaining the rank bound of the larger support. The plane improvement is used on every 32nd auxiliary row block and every eighth primary row block at all four rates. All other blocks retain their earlier bounds.

| Rate | Primary $(m_4,W_4,v_4,l,b)$ | Auxiliary $(m,W,v,c)$ |
|---|---|---|
| $1/2$ | $(2330,1601,3110,39,50)$ | $(7600,5320,10187,855)$ |
| $1/4$ | $(2330,2202,4099,44,49)$ | $(8000,7520,14190,1128)$ |
| $1/8$ | $(2850,3249,6575,64,55)$ | $(8000,9040,18696,1020)$ |
| $1/16$ | $(2850,3734,8642,67,67)$ | $(8000,10600,24757,1248)$ |

| Rate | $L_4$ | $R_4$ | Auxiliary $R$ |
|---|---:|---:|---:|
| $1/2$ | 1680770730503 | 17685913755502089 | 22062865650432683601 |
| $1/4$ | 1100360007448 | 52638986006690597 | 81529962451774407591 |
| $1/8$ | 882508089986 | 334290166596813304 | 142578061077408952375 |
| $1/16$ | 582615962286 | 541467661842871322 | 251401596398537735661 |

Linear limits start at weight four. Quadratic-product limits start at weight eight. A zero means that the weight is removed. For quadratic weight eight this uses both the high-contact test through degree eleven and the ordinary degree-twelve boundary.

| Rate | Linear limits | Quadratic-product limits |
|---|---|---|
| $1/2$ | $20,18,14,8$ | none |
| $1/4$ | $26,24,22,18,14,8$ | $0,4$ |
| $1/8$ | $33,31,28,25,22,17,10$ | $0,5$ |
| $1/16$ | $41,39,36,33,29,24,17,9$ | $21,14,7$ |

For every nonzero entry $d$ at weight $w$, check (16) at $(d+1,w,q)$. After the table check at the next weight and total degree $\lceil w/4\rceil$. These ordinary tests cover all higher degrees and weights by monotonicity. In particular the next-weight test for $q=2$ is at or below weight twelve and covers all $q\ge3$, since $w\ge4q$. Additional intermediate zero entries are harmless.

The exact ceilings of (28) are

| Rate | Complete charge ceiling |
|---|---:|
| $1/2$ | 141643416418641024302944487569656577451 |
| $1/4$ | 147844613868592547589738396273405767318 |
| $1/8$ | 98943997626605797928633389050857529844 |
| $1/16$ | 145678309181739769545662137901120235960 |

The critical quotient tests have the following positive margins.

| Rate | Critical $(d,w,q)$ | Source surplus minus quotient loss | Primary contact margin |
|---|---|---:|---:|
| $1/2$ | $(9,7,1)$ | 26656899034083501181 | 169555503 |
| $1/4$ | $(5,9,2)$ | 215956341664262938613 | 128667144 |
| $1/8$ | $(12,8,2)$ | 961422359439147141490 | 139604260 |
| $1/16$ | $(15,9,2)$ | 887768962728880810965 | 3543792 |

Each complete charge ceiling lies strictly below
$$
\left\lfloor P_{\rm BLS}/2^{128}\right\rfloor
=154095187621958656428822154526901524485.
$$
Together with (3), (14)–(18), this proves the stated safety counts within the inherited primary theorem. The bound is uniform in the received word and in the injective grid. Packing transfers it to every positive interleaving width. Budget monotonicity transfers it from $P_{\rm BLS}$ to every larger prime. Finally, safety at $n-A$ errors means that the first failing integer is at least $n-A+1$. No closed-ball boundary is shifted in the opposite direction.

## 8. Limits of the estimate

The scalar width can be tightened by keeping each multiplier's actual derivative weight $u$. Replace the summand in (17) by
$$
(K_i-D_0|\alpha|+u+\gamma)_+-(K_i-D_0|\alpha|+u)_+,
\qquad K_i=mA-i(D_0d-w+\gamma).
$$
This is valid pointwise, but it is not monotone in $w$. For
$(m,W,v,c)=(1,8,7,3)$, $A=6,D_0=5,d=2,q=1$, the refined losses at $w=4,5$ are respectively $0,1$. Thus a fixed-weight improvement cannot silently replace a terminal higher-weight test. The certificates above retain (17) for coverage.

The plane estimate also is not an exact rank formula. At
$(t,W,M,c,y)=(14,20,14,1,17)$, there are 279 retained columns. Elimination over $\mathbb F_{65537}$ gives rank 272. The grouped interval estimate gives rank at most 277.

The source truncation is substantive at sixteenth rate. Keeping degree 24,758 would impose
$$
A\ge\left\lceil(2^{26}-1)24758/8000\right\rceil=207685154.
$$
Truncating to 24,757 removes this restriction while retaining the same local rank bound. Both caps exceed $m+W$, and no local layer contributes at $t\ge m+W$. Recomputing the moments gives
$$
Z=410363546295372989,\quad P=5978744875852802999152,\quad
U=3409708779761578284504.
$$
At the reported $A=207683305$, the binding $(15,9,2)$ quotient margin is $887768962728880810965$. At one fewer agreement it is $-2250759524120925417343$. The primary contact margin is $3543792$. This identifies the obstruction to advancing another step with these inputs. A product with degrees $(15,9)$ and last-variable degree two would need a tighter charge or a new way to exclude it.

## Reproduction

Run from the repository root with Python assertions enabled and a C++17 compiler.

```sh
python3 -B scripts/probes/fourth_order_lists/test_coupled_incidence.py
python3 -B scripts/probes/fourth_order_lists/coupled_incidence.py --rates 2 4 8 16
```

The [verifier](../../../scripts/probes/fourth_order_lists/coupled_incidence.py) regenerates both ranks from the support parameters via the [plane counts](../../../scripts/probes/fourth_order_lists/full_planes.cpp) and the [block summation](../../../scripts/probes/fourth_order_lists/full_planes.py). Its integer search proposes candidates. The explicit final inequalities establish each certificate. The [tests](../../../scripts/probes/fourth_order_lists/test_coupled_incidence.py) include direct interval populations, elimination on small matrices and a counterexample to monotonicity of the refined loss.

For $W\le12000$, each unsigned per-degree total is bounded by $W\binom{W+4}{4}<2^{64}$. The 32 signed interval terms together have absolute sum at most $32\binom{4W+12}{4}<2^{63}$. The final summation uses arbitrary-precision integers.
