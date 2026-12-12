# Singular four-site minors in Paley tournaments

Let $p\equiv3\pmod4$ be prime, $d=(p-1)/2$, and $X$ any $n\ge4$ sites of $\mathbb P^1(\mathbb F_p)$. Write $N(X)$ for the number of unordered four-subsets on which the projective Paley sign matrix is singular over $\mathbb F_3$. If $n/\sqrt p\to c>\sqrt2$, the density $N(X)/\binom n4$ is bounded below by a positive constant depending only on $c$. For example, at $c=3/2$ its limit inferior is at least $27/7600$. At $p=65539$, every 384-site set has at least **3,223,680** singular four-subsets out of 891,881,376.

The stronger condition that all four-site minors are nonsingular forces $n(n+1)\le 2p+10$. Coupling the residual polynomials at more cuts gives $n\le\sqrt{2p}-1+O(p^{-1/6})$. Both statements are proved in [the consecutive-window argument](#coupling-the-polynomials-at-consecutive-cuts).

A sorted tournament with few cyclic triples is close to a linear order in a precise weighted sense. A linear order makes every consecutive block look very biased against the outside. The bias within the block also contributes to the positive-part row estimate. Averaging over cyclic starts lets us control the total loss from a backward edge by its length, the quantity that cyclic triples already control.

Satake uses one cut and the Hanson–Petridis bound to control the size of an exactly transitive subtournament. Here we count the cyclic triples forced at **every pivot** and then all singular four-subsets. The earlier Gram-energy estimate gives positive density for $c>\sqrt{(3+\sqrt6)/2}$. The unrestricted Paley conjecture requires density $1/4$ up to a power saving for every polynomial size. [Satake, Appendix, Theorem 18](https://arxiv.org/pdf/2011.02907#page=12) · [Hanson and Petridis, Theorem 1.2](https://arxiv.org/pdf/1905.09134) · [Earlier Gram-energy bound](paley-signed-square-root.md#what-the-four-site-count-gives-in-each-prime-class) · [Four-site equivalence](paley-four-site-rank.md)

## Finite theorem

Take integers $1\le x$, $2x\le a\le\min(n,d+1)$, and put
$$
 \Delta = x\left[\frac{n^2}{4}-d-\frac{x^2+2}{3}
                    -\left(a-\frac n2-x\right)^2\right],\qquad
 T=\left\lceil\frac{n\max(0,\Delta)}{8a-4}\right\rceil .
$$
Each vertex of $X$ lies in at least $T$ singular four-subsets, and
$$
                 N(X)\ge\left\lceil nT/4\right\rceil.              \tag{1}
$$
Any admissible $(a,x)$ may be used. Taking $a=\lfloor n/2\rfloor+x$ maximizes $\Delta$ at fixed $x$ when admissible. A slightly smaller $a$ can improve the ratio in $T$. The finite example above uses $(a,x)=(244,58)$, giving $T=33580$.

For $a/n\to y$, $x/n\to z$, $0<2z<y<1$, and $n/\sqrt p\to c>0$, (1) gives
$$
 \liminf\frac{N(X)}{\binom n4}\ \ge\
 \frac{3z}{4y}
 \left[\frac14-\frac1{2c^2}-\frac{z^2}{3}
            -(y-1/2-z)^2\right]_+.                              \tag{2}
$$
Here $[u]_+=\max(0,u)$. For $c>\sqrt2$ set $z=\sqrt{1/4-1/(2c^2)}$ and $y=1/2+z$. This gives $z^3/(2y)>0$. For $c=3/2$ choose $y=19/30$ and $z=3/20$ to obtain the stated numerical bound.

## The projective row budget

Use nonzero lifts $v_i$ of the sites and put $P_{ij}=\chi(\det(v_i,v_j))$, with $\chi(0)=0$. Thus $P$ is skew and $P_{ij}\in\{-1,1\}$ off the diagonal. For a source set $A\subseteq X$, $|A|=a$, let $w_i\in\{-1,1\}$ be arbitrary source signs and let $W_j=\sum_{i\in A} w_i P_{ij}$. Then
$$
 \sum_{j\in X}\frac14\left[W_j^2-(a-\mathbf1_{j\in A}-2x)^2\right]_+
                  \le x(d+a-2x).                               \tag{3}
$$

Choose an affine chart whose pole is outside $A$. Projectivities and changes of lifts multiply entries by a global sign and one sign at each endpoint, so we can absorb the source signs and ignore target signs after squaring. With the standard finite lifts $(u,1)$ the signed row estimate on the whole affine field gives (3) with a deduction of $(x-s)_+(a-x-s)_+$, where $s$ is the minority count of the resulting source signs. The omitted pole with lift $(1,0)$ has $|W_\infty|=a-2s$. Its cost is precisely that deduction. Adding the pole and restricting to $X$ gives (3). [Signed row estimate, equation (1)](paley-signed-square-root.md#finite-row-estimate) · [Lean theorem `signed_row_estimate`](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedSquareRoot.lean)

## Sorting at a pivot

Choose any pivot and switch signs at the other vertices so its outgoing entries are all $+1$. Direct $i\to j$ when $P_{ij}=1$. For a triple $i,j,k$ away from the pivot, the four-site Pfaffian in the order pivot, $i,j,k$ is $P_{ij}+P_{jk}+P_{ki}$. Its square vanishes modulo three exactly for a directed cyclic triple. Hence the number $t$ of cyclic triples in the remaining $m=n-1$ vertices counts precisely the singular four-subsets containing this pivot.

Order the remaining vertices by nonincreasing outdegree $d_1,\dots,d_m$ within their tournament and prepend the pivot. Write $E$ for the backward pairs $(i,j)$ with $1\le i<j\le m$, $P_{ij}=-1$. Put $b_i=m-i$ and $D_j=\sum_{i\le j}(b_i-d_i)$. Within a prefix of length $j$, the total number of wins is fixed. Consequently $D_j$ counts backward pairs crossing that cut and $D_m=0$. Count the transitive triples by their unique source, then use summation by parts to get
$$
 2t=\sum_{i=1}^m(b_i^2-d_i^2)
    =\sum_{j<m}D_j(1+d_j-d_{j+1})
    \ge \sum_{j<m}D_j =\sum_{(i,j)\in E}(j-i).                 \tag{4}
$$
The first equality uses $\sum b_i=\sum d_i$ and $\sum_i\binom{b_i}2=\binom m3$. Ties in the sorting can be resolved arbitrarily.

## All cyclic starts

For each of the $n$ cyclic rotations of the resulting linear order, switch signs at the vertices moved from the beginning to the end. This reverses exactly the comparisons whose ordering reversed. Thus the pairs disagreeing with the forward order still have precisely the original unordered endpoints in $E$. Inequality (3) still holds. In each rotated order take $A$ to be the first $a$ positions, with all signs $+1$ after switching.

For the ideal forward tournament the column sums at positions $1\le r\le n$ are
$$
 u_r=\begin{cases} 2r-a-1,&r\le a,\\ a,&r>a.\end{cases}
$$
The outside positions cost $(n-a)x(a-x)$ in (3). Inside, the two ends contribute a total
$$
 2\sum_{j=0}^{x-1}(x-j)(a-1-x-j)
       = x(x+1)\left(a-\frac{4x+2}{3}\right).
$$
When $a=2x$ the last summand is zero. Subtracting the budget in (3) gives exactly $\Delta$.

For the actual tournament let $W_r$ denote its rotated column sums. Define $h_r=u_r$ when $u_r^2>(a-\mathbf1_{r\le a}-2x)^2$ and $h_r=0$ otherwise. At an inside position the $h_r$ are nondecreasing from a value at least $-(a-1)$ to at most $a-1$. At every outside position $h_r=a$. The convex cost in (3) at $W_r$ is at least its ideal value plus $h_r(W_r-u_r)/2$. Indeed this follows from the tangent inequality for the quadratic on the positive part and from nonnegativity elsewhere.

For a backward pair with rotated positions $r<s$, the differences at columns $r,s$ are respectively $2\mathbf1_{s\le a}$ and $-2\mathbf1_{r\le a}$. Its contribution to the possible loss in the tangent bound equals
$$
 L(r,s)=
 \begin{cases}
  |h_s-h_r|,& r,s\le a,\\
  a,& r\le a<s,\\
  0,& r,s>a.
 \end{cases}
$$
Extend $L$ symmetrically and put $L(r,r)=0$. This is a pseudometric. Inside it is distance on the line, all outside points coincide, and the inside diameter is at most $2a-2$, less than the cost $2a$ of a detour through the outside. The sum of distances around the cyclically ordered positions is at most $4a-2$, using the inside diameter and two crossings of cost $a$. If $a=n$ the return edge costs at most the inside diameter.

Fix an original pair $(i,j)\in E$. In each rotation, follow the $j-i$ consecutive steps from $i$ to $j$ on the circle. The triangle inequality bounds the loss of this pair by the cost along those steps. Over all rotations every step of the circle is used $j-i$ times. Summing the tangent bound over all starts and applying (4) gives
$$
 n\Delta \le (4a-2)\sum_{(i,j)\in E}(j-i)\le (8a-4)t.
$$
This proves the pivot bound. Each singular four-subset is counted at its four pivots, proving (1).

## Where the row tests stop

The test family (3), restricted to the $n$ sites, admits a completely transitive abstract sign matrix whenever $\lfloor n^2/4\rfloor\le d+1$. All its four-site minors are nonsingular modulo three. This isolates a limitation of the row inequalities even if one can choose the sources, the signs and the determinant widths independently on every test.

To prove this, consider an arbitrary source set with its signs in transitive order $w_1,\dots,w_a$, and put $\sigma=\sum_i w_i$. Outside the source set the cost per site is at most $x(a-x)$. Inside, the signed column sums are the successive edge midpoints of the walk
$$
 q_0=-\sigma,\qquad q_j=q_{j-1}+2w_j,\qquad q_a=\sigma.
$$
The sorted absolute midpoints are coordinatewise bounded by those of the increasing walk from $-a$ to $a$. Indeed extend the walk by its pointwise negative to a closed walk of $2a$ steps. If any absolute midpoint exceeds a threshold $b\ge0$, the closed walk has both a midpoint above $b$ and one below $-b$. It must traverse each midpoint level of parity $a-1$ in $[-b,b]$ at least twice, once in each direction. Halving gives at least as many low midpoints as on the increasing walk. If no absolute midpoint exceeds $b$, the same comparison is automatic. The inside cost is increasing in the absolute midpoint, so the original forward prefix attains the maximum total cost. Its excess over (3) is
$$
 \Delta\le x\left[\left\lfloor n^2/4\right\rfloor-d-(x^2+2)/3\right]\le0.
$$
Conversely, when $\lfloor n^2/4\rfloor>d+1$ and $n\le p$, the forward prefix with $x=1$, $a=\lfloor n/2\rfloor+1$ violates (3). At $n=p+1$ take $a=d+1$ and $x=1$, giving $\Delta=d^2+d-1>0$. The claimed obstruction concerns restrictions of the tests to the proposed sites. It supplies no embedding of an abstract order in the Paley tournament.

## Coupling the polynomials at consecutive cuts

The row tests discard the coefficients of the underlying polynomials. Retaining them yields a stricter bound even when all those tests pass. Suppose $N(X)=0$. Write
$$
 h=\lceil n/2\rceil,\qquad a=\lfloor n/2\rfloor+1,\qquad
 r=d+1-\lfloor n^2/4\rfloor.
$$
Then for every $2\le k\le\lfloor n/2\rfloor$,
$$
                   k r\ \ge\ (k-1)(h-k^2).                     \tag{5}
$$
In particular $k=2$ gives **$n(n+1)\le2p+10$**. Equality holds at $p=31$ on the projective set consisting of infinity and $0,1,8,5,2,9,10$. At $p=100151$, the two-window test permits $n=447$, while $k=4$ excludes it since $r=124$ and $h=224$. Taking $k$ of order $h^{1/3}$ gives $r\ge h-O(h^{2/3})$, hence $n\le\sqrt{2p}-1+O(p^{-1/6})$ for sets near the square-root boundary.

Every transitive affine subtournament on $m$ vertices gives such a set with $n=m+1$ by adjoining infinity. Conversely, switching at any pivot of an all-nonsingular set gives an order, since a tournament with no cyclic triple is transitive. Choosing that pivot as infinity realizes the remaining vertices as a transitive affine tournament, possibly with the order reversed. This uses that all entries from infinity are equal, so after normalizing one pivot row the only ambiguity under a projectivity is a common sign on the remaining tournament.

### Residual polynomials and exterior logarithmic derivatives

By (1) and the preceding threshold calculation, $n\le p$ and $r\ge0$. Choose a finite chart containing all $n$ sites. There is an ordering $q_1,\dots,q_n$ and a choice of signs $s_i$ such that $s_i s_j\chi(q_i-q_j)=1$ for $i<j$. Let $A$ be any consecutive $a$-site interval in this order, let $\partial A$ consist of its two endpoints, and put $B=X\setminus A$. Set $V_U(Z)=\prod_{u\in U}(Z-u)$ and $D=d+a-2<p$. Consider
$$
 H_A(Z)=\sum_{q_i\in A}\frac{s_i (Z-q_i)^D}{V_A'(q_i)}.
$$
For $t\in B$, $s_i\chi(t-q_i)$ is constant over $q_i\in A$. This also holds at $t\in\partial A$ upon omitting $q_i=t$. The identity $\sum_{u\in A} f(u)/V_A'(u)=0$ for $\deg f<a-1$ now forces the factorization
$$
 H_A=V_B^{a-1}V_{\partial A}^{a-2} R_A,\qquad
                         \deg R_A\le r.                          \tag{6}
$$
Indeed the coefficient of $(Z-t)^j$ for $0\le j\le a-2$ uses the power $(t-q_i)^{a-2-j}$ after taking out the constant character. At an endpoint use only $j\le a-3$ so the omitted site contributes zero. The residual degree is at most $D-(n-a)(a-1)-2(a-2)=r$.

For every exterior $t$ the next two coefficients at degrees $a-1$ and $a$ in $Z-t$ are proportional, with the **same** nonzero sign, to
$$
 \binom{D}{a-1}\frac1{V_A(t)},\qquad
 \binom{D}{a}\frac{V_A'(t)}{V_A(t)^2}.
$$
Here partial fractions give $\sum_{u\in A}1/((t-u)V_A'(u))=1/V_A(t)$ and differentiation gives the corresponding squared-denominator identity. In particular $R_A(t)\ne0$. Taking the ratio and using (6), with $\gamma=a-1+(d-1)/a$ in $\mathbb F_p$, gives
$$
 \frac{R_A'(t)}{R_A(t)}
 +(a-2)\sum_{u\in\partial A}\frac1{t-u}
 -\gamma\sum_{u\in A}\frac1{t-u}
       =-(a-1)\sum_{v\in X\setminus\{t\}}\frac1{t-v}.             \tag{7}
$$
The right hand side is independent of the window.

### A Wronskian on the shared exterior

Use $k$ windows $A_i=\{q_i,\dots,q_{i+a-1}\}$ for $1\le i\le k$. The common exterior $E$ has $b=h-k$ points. Only the $2k$ sites in $U=\{q_1,\dots,q_k,q_a,\dots,q_{a+k-1}\}$ can change membership or serve as endpoints. For $u\in U$ let $c_{iu}$ be the representative in $[0,p-1]$ of
$$
     \gamma(\mathbf1_{u\in A_1}-\mathbf1_{u\in A_i})
                      +(a-2)\mathbf1_{u\in\partial A_i}
$$
and put $F_i=R_{A_i}\prod_{u\in U}(Z-u)^{c_{iu}}$. Equation (7) makes $F_i'/F_i$ the same for all $i$ at every $t\in E$. These are nonzero denominator evaluations.

For a family $I$ of $j$ indices let $W_I$ be the determinant of ordinary derivatives of orders $0,\ldots,j-1$ of their $F_i$, with columns indexed by $i$. Set $J=\binom j2$ and
$$
       W_I^*=W_I\prod_{u\in U}(Z-u)^{J-\sum_{i\in I}c_{iu}} .
$$
This is polynomial because each determinant term differentiates only $J$ times in total. If nonzero, it has degree at most
$$
                           jr+(2k-2)J.                          \tag{8}
$$
For this saving at infinity observe that the formal degree caps $r+\sum_u c_{iu}$ are all congruent modulo $p$, since both windows in each difference have the same size and there are two endpoints. Raise them to the largest cap $L$ by multiplying each column polynomial by the corresponding power of $Z$, whose exponent is divisible by $p$. All derivatives preserve those factors. A constant change of basis gives $j$ distinct degrees at most $L$, losing at least $J$ in their sum. Differentiation in the determinant loses another $J$. Removing the column factors gives $\deg W_I\le jr+\sum_{i,u} c_{iu}-2J$, proving (8).

At every $t\in E$, a nonzero $W_I^*$ vanishes to order at least $j-1$. The $F_i$ share one logarithmic derivative there. In a basis adapted to order of vanishing, the first order is zero and all others are distinct and at least two. Hence the sum of the orders is at least $J+j-1$, and differentiation costs at most $J$. None of the normalizing factors vanishes at $t$.

### Why the Wronskian cannot collapse

Suppose (5) fails, so $r<(1-1/k)b-(k-1)^2$. For any nonzero $W_I^*$ the remaining degree after the exterior zeros is at most
$$
 jr+(k-1)j(j-1)-(j-1)b
       <(1-j/k)b-(k-1)j(k-j).                                  \tag{9}
$$
For $j=k$ this is impossible. For $j<k$ it is less than $b\le a-2$. We show inductively that the first $j$ columns do have a nonzero Wronskian for every $j\le k$.

The first column is nonzero by (6) and the exterior coefficient calculation, since failure of (5) implies $b>0$. Suppose $W_{\{1,\dots,j\}}\ne0$ but the next Wronskian is zero. Solving the first $j$ derivative rows gives rational coefficients $f_i$ expressing column $j+1$ in the previous columns, with the same identity also holding in derivative row $j$ by the zero determinant. Differentiating rows $0,\ldots,j-1$ and subtracting the next row shows every $f_i'=0$, by invertibility. Every nonzero $f_i$ therefore has order divisible by $p$ at every finite point, as is seen by differentiating its local leading term.

Choose any $i$ with $f_i\ne0$. Cramer's rule expresses it up to sign as the ratio between the Wronskian replacing column $i$ by $j+1$ and the original one. At $q_{j+1}$ the old windows all contain this site in their interiors, whereas the new window starts there. Thus the exponent $c$ at this site is zero on every old column and $a-2$ on the new one. After normalization the two nonzero determinants each have order in $[0,a-2)$ there by (9). Undoing normalization gives
$$
                  0<\operatorname{ord}_{q_{j+1}} f_i
                              <2(a-2)<p,
$$
a contradiction. This proves nonvanishing and hence (5).

## Verification

The [finite verifier](../../../scripts/probes/probe_paley_tournament_cuts.py) enumerates all labeled tournaments through five nonpivot vertices, checks the tangent and rotation bounds directly, and tests the abstract order obstruction for every signed source on up to eight sites. It also checks the singularity criterion and the density bound on every projective subset at $p=3,7,11$, and reproduces the 384-site certificate. It verifies the residual factorizations and shared logarithmic derivatives on subsets of the eight-site equality example. The sorting, rotation and Wronskian arguments above are written proofs.

~~~sh
python3 -B scripts/probes/probe_paley_tournament_cuts.py
~~~
