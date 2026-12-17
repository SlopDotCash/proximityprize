# Counting weighted hits twice

For even redundancy, a received pair at the unique decoding radius on an injective grid of length \(n\) has at most \(n\) bad scalars. Here is a weighted form with a second use. It gives **at most \(rn\)** rows strictly assigned to one differential equation of degree \(r\) in the highest derivative, provided its leading coefficient is affine in the message value and stays nonzero on those rows. This includes equations of arbitrarily high order and arbitrary scalar degree. The bound \(n\) for \(r=1\) is attained.

The first determinant is a linear-in-value interpolation test. Its failure puts the selected rows on a rational graph together with some exceptional scalar fibres. One can choose three noncollinear rows to bound the misses on that graph as in [the plane argument](mca-plane-population.md). There is a stronger way. The graph has a degree, and **one degree lower every maximal minor on the graph is nonsingular**. Averaging the order bound on those minors makes the coefficient of the miss count differ by exactly one from the first estimate. This is how we get the sharp constant. The proof uses elementary linear algebra over the function field, including when there are repeated roots at a physical site.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/McaSignedHits.lean) checks the integer implications of the two degree comparisons, the nonlinear count and the line case. The determinant arguments, differential application and sharpness are written proofs.

## 1. A weighted theorem on arbitrary evaluation points

Take distinct sites \(x\) in a field \(F\) with lines \(L_x(Z)=u_x+Zv_x\). For each of \(M\) distinct labels \(z_i\) take a polynomial \(P_i(X)\) of degree at most \(D=k-1\ge0\). Call a site a hit for \(i\) if \(P_i(x)=L_x(z_i)\). Require that on some subset of its hits each row has no simultaneous degree-at-most-\(D\) explanation of the two received words. This remains true on the full set of hits.

Let \(r\ge1\) be an integer and choose common integer weights \(0\le q_x\le r\). Put \(Q=\sum q_x\), \(d_0=rD\). Suppose for every row
\[
       \sum_x q_x(2\,{\bf1}_{i\ {\rm hits}\ x}-1)\ge d_0+1.         \tag{1}
\]
Then
\[
                              M\le rn .                            \tag{2}
\]
In fact \(M\le Q\) unless all the rows lie on a single line over \(F(X)\). Only the line case uses nonjointness. The weights may be chosen separately for each group to which one applies the bound.

Assume \(M>0\), so \(Q\ge d_0+1\). Set \(H=\lfloor(Q-d_0+1)/2\rfloor\). Evaluate
\[
                1,Z,\ldots,Z^H,\quad Y,ZY,\ldots,Z^{H-1}Y
\]
at \((z_i,P_i(X))\) over \(F(X)\). A nonzero square minor on all columns has degree at most \(HD\). At \(x\) subtract \(Z^a L_x(Z)\) from \(Z^aY\) for \(0\le a<H\). For \(a_x\) hits among the selected rows, every determinant term vanishes to order at least \((a_x-H-1)_+\). Thus with \(I=\sum_x q_x a_x\),
\[
       Hd_0\ge I-(H+1)Q,\qquad
       2I\ge(2H+1)(Q+d_0+1).
\]
Together these give \(Q\ge d_0+2H+1\), impossible. There is a relation even if there are fewer rows than columns.

A scalar-only relation costs at most \(H\le Q\) rows. Otherwise remove scalar content in \(F(X)[Z]\), discarding at most its degree in labels. Write the remaining equation as
\[
                          a(X,Z)Y-b(X,Z)=0
\]
of total degree \(j\) in \(Z,Y\), with \(a\ne0\) and \(a,b\) coprime over \(F(X)\). Choose the coefficients polynomial in \(X\) with no common factor in \(F[X]\). Thus at every physical site the polynomial is still nonzero. Let \(v\) be the actual discarded count, \(N=M-v\). We have
\[
                      2(v+j)+d_0\le Q+1.
\]
If \(N\le2j-1\) this already gives \(M\le Q\). Otherwise \(N\ge2j\). Call \(x\) an identity site if \(a(x,Z)L_x(Z)=b(x,Z)\) identically. On such a site at most \(j-1\) graph rows miss, by the degree of \(a(x,Z)\). Elsewhere at most \(j\) graph rows hit. Write \(R\) for the total weight of the identity sites and \(L\) for their total weighted misses among graph rows. Sum (1) on those rows. Outside the identity sites the signed sum is nonpositive since \(N\ge2j\), hence
\[
                  2L+N(d_0+1)\le NR,\qquad L\le(j-1)R.            \tag{3}
\]

### The second minor

Assume \(j>1\), and put \(b_0=j-1\). Use the same columns with \(H=b_0\). Every choice of \(2b_0+1\) graph rows now gives a nonzero determinant. Indeed any other relation \(\alpha Y-\beta\) of degree at most \(b_0\) gives \(\alpha b-a\beta\) of degree at most \(2j-2\) in \(Z\). This must vanish identically by the \(2j-1\) distinct labels. Coprimality then makes the relation a multiple of the graph equation, impossible at this degree.

At each identity site the order is at least \(b_0\) minus the number of misses among those rows. Average over all subsets of size \(2b_0+1\). The degree bound scaled by \(r\) gives
\[
            N b_0 R\le N b_0 d_0+(2b_0+1)L.                       \tag{4}
\]
Multiplying the first inequality of (3) by \(b_0\) and comparing with (4) gives \(N b_0\le L\). So \(N\le R\). Substituting the upper bound on \(L\) into (4) gives
\[
            NR\le Nd_0+(2b_0+1)R\le(d_0+2j-1)R.
\]
Consequently \(M=N+v\le d_0+2j-1+v\le Q-v\).

### A line

If \(j=1\), interpolate two graph rows in the label. The line is \(Y=P_0(X)+ZP_1(X)\) with both degrees at most \(D\). First suppose some row lies off this line. Such a row must have been discarded. It can hit at most \(D\) identity sites, by subtracting the line. Elsewhere it has at most \(Q-R\) weight available. For the \(N\) retained rows each site outside the identities pays for at most one hit. Consequently
\[
      2R+1\le Q+d_0,\qquad
      N(Q+d_0+1)\le 2NR+2(Q-R).
\]
Multiply the former by \(N-1\) and combine to obtain \(2N+d_0\le Q+1\). As \(2v+d_0+1\le Q\), this proves \(M\le Q-d_0\).

If every row lies on the line, the pair \(P_0,P_1\) explains the received words at all its identity sites. Each row must hit some other site, and these sites are distinct. This gives \(M\le n\), completing (2). If all rows have at least \(A\) hits the usual count gives \(M\le n-A+1\), since with \(c\) identity sites we have \(M\max(1,A-c)\le n-c\).

The noncollinear conclusion even works with real weights in \([0,1]\) and any real surplus \(\tau>0\) over \(D\). Divide weights and \(D\) by \(\tau\) in the argument to obtain \(M\le\sum_x w_x/\tau\). Only \(H,v,j,N\) need to be integers. In particular one can apply the count with the actual minimum surplus.

## 2. Application to differential equations

Use the [strict assignment rule](mca-third-quotient.md) on any collection of scalar witnesses. Fix a differential polynomial \(G\) of positive order \(s\) and degree \(r\ge1\) in \(V=U_s\). Write \(Y=U_0\), take divided jets \(U_a=P^{(a)}/a!\), and assume characteristic zero or greater than \(s\). Equivalently use Hasse jets throughout, since only backward Taylor expansion is needed. There is no bound on the scalar degree or on the degrees of the lower jet terms. Write \(B\) for the leading coefficient in \(V\).

**Claim.** At most \(rn\) strictly assigned rows have a nonzero specialized leading coefficient \(B_i\in F[X]\), provided \(B\) has degree at most one in \(Y\). The same result holds under the more general local test below.

Let $\delta=\max(\deg_X+D\cdot\text{total jet degree})$ on terms of $G$. At site $x$ use $T=X-x$, let $V=U_s$, and put
$$
 C=L_x(Z)-\sum_{a=1}^{s-1}(-T)^a U_a,\qquad
 W_0=Y-C+(-T)^s V.
$$
Let $m=m_x$ be the order after setting $W_0=T^{s+1}E$ with all other variables free. This is the backward contact order. At a hit, $W_0$ on the trajectory has order at least $s+1$ by Taylor expansion. Strict assignment means
$$
 \sum_{x\text{ marked hit of }i}m_x>\delta.                         \tag{5}
$$
It implies $G=0$ along the trajectory. Use all true hits hereafter. Write $G=\sum_{l=0}^r B_l V^l$, $B=B_r$, $b=\deg_Y B$. Suppose $B_i$ is nonzero as a polynomial on row $i$. Then
$$
 \sum_x\operatorname{ord}_x B_i\le\delta-rD.                         \tag{6}
$$

Here is the local estimate. Expand $B$ in $Y-C$ with coefficients $b_j(T,Z,U_1,\ldots,U_{s-1})$. Then
$$
 \operatorname{ord}_T b_j\ \ge\
 \max\left(0,\ m-r-sj,\ \left\lceil\frac{s(m-sj)}{s+1}\right\rceil\right). \tag{7}
$$
Work over the field of the other free variables. Take the homogeneous part of degree $r+j$ in $Y-C,V$ after the translation. Substitute $Y-C=T^s t,V=1$ and collect any nonzero coefficient $P(t)$ of $T^u$. The bound $\deg_V G\le r$ before substitution gives $t^j\mid P$. Alternatively expand in $W_0,V$. The coefficient of $W_0^a V^{r+j-a}$ has order at least $\max(0,m-(s+1)a)$ by the free contact substitution. Its contribution requires $sa\le u$, $a\ge m-u$. Thus $P$ has degree at most $\min(r+j,\lfloor u/s\rfloor)$ and is divisible by $(t+(-1)^s)^{(m-u)_+}$. The roots are distinct, giving
$$
 j+(m-u)_+\le\min(r+j,\lfloor u/s\rfloor).
$$
Use $u=sj+\operatorname{ord} b_j$ for any nonzero $b_j$. The coefficient of $t^j$ is nonzero there. This proves (7).

Put $q_x=\min(r,\lfloor m_x/(s+1)\rfloor)$. At a hit, $Y-C$ has order at least $s$, hence (7) gives order at least $m_x-q_x$ for $B_i$. At a miss we need only $q_x$. A sufficient local test at each site is
$$
 \max\left(0,\ m_x-r-sb,\ \left\lceil\frac{s(m_x-sb)}{s+1}\right\rceil\right)\ge q_x. \tag{8}
$$
This always holds for $b\le1$. Indeed if $l=\lfloor m_x/(s+1)\rfloor\ge1$, the ceiling for $b=1$ is at least $sl-s+1\ge l$. Also one can test the actual coefficients directly or check the orders only on actual misses. Combining (5) and (6) gives
$$
 rD<\sum_x (m_x{\bf1}_{\rm hit}-\operatorname{ord}_x B_i)
 \le\sum_x q_x(2{\bf1}_{\rm hit}-1).
$$
This proves (1) by integrality.

**Separant version.** Let $S=G_V$, nonzero along each row. At a hit $\operatorname{ord} S_i\ge m-1$ by differentiating in the free $V$ and adjusting the $E$ variable (multiply the first derivative by $T$ and add $(-1)^s$ times the second). If $m\le s$, the free derivative already gives order $\ge m$ since the correction is a multiple of $T^s$. Thus whenever $G(x,Z,Y,U_1,\ldots,V)$ is independent of $V$ at all sites of contact $m>s$, (1) holds with $r$ replaced by $1$ and weights $\mathbf1_{m>s}$. Indeed at misses on these sites $S_i$ also vanishes, and its degree is at most $\delta-D$. It suffices more generally that this vanishing hold at the actual misses.


## 3. What equality at unique decoding forces

Suppose \(n=k+2e\) with \(e\ge1,\ k\ge2\), and \(A=n-e\). Every row with at least \(A\) hits has (1) for \(q_x=r=1\), since \(2A-n=k\). We get \(M\le n\). Assume equality.

The all-line case costs at most \(e+1<n\). The line with an outsider and \(N\le2j-1\) alternatives each cost at most \(n-D<n\). So \(j>1\) and the nonlinear inequalities force
\[
 v=0,\qquad j=e+1,\qquad R=N=n,\qquad L=ne .
\]
Thus every site is an identity site, each misses exactly \(e\) rows and each row misses exactly \(e\) sites. At each site \(a(x,Z)\) has precisely the \(e\) missed labels as roots, since all are zeros, \(\deg_Z a\le e\) and \(a(x,Z)\ne0\).

We now determine the degrees in \(X\). Use the first determinant's monomials with cap \(h=n-j=A-1\). The kernel on all \(n\) rows consists exactly of multiples of \(aY-b\). Indeed a nonmultiple would give a nonzero cross product in \(Z\) of degree at most \(h+j-1=n-1\) vanishing at all \(n\) labels. The multipliers are the scalar powers through \(h-j\), so their span has dimension \(h-j+1=D\). This leaves row rank \(2h+1-D=n\). For
\[
          \delta=\max(\deg_X a+D,\deg_X b)
\]
the [complementary minor argument](mca-signed-minor.md) gives \(D\delta\le hD\). Explicitly, maximal evaluation minors are proportional up to signs to complementary multiplication minors by the common kernel. Their ratio is polynomial since the multiplication still has full rank at every finite \(X\) by primitivity. Give each value column weight \(D\) and the others zero. The leading weighted multiplication matrix is injective by multiplication by a nonzero polynomial. Some multiplication minor therefore has degree \(D\delta\) less its row weights. The complementary evaluation minor has degree at most the remaining weight from the total \(hD\). This gives the claimed bound and \(D>0\).

Consequently
\[
       \deg_{X,Z}a\le(e,e),\qquad \deg_{X,Z}b\le(A-1,e+1)            \tag{9}
\]
where the pairs are separate degree caps. At label \(z_i\), \(a(X,z_i)\) is nonzero by coprimality and \(b_i=a_iP_i\). It vanishes at its \(e\) misses, so it is a nonzero scalar times the error locator. Thus the same polynomial supplies both the row and the column locators. This shows why coordinate degree, invisible in the initial graph interpolation, matters at equality.

### One differential equation for every equality family

Let \(H_0(X)=\prod_x(X-x)\). There are unique polynomials \(u,v\) of bidegrees at most \((A,e)\) and \((e+1,e-1)\) such that
\[
                         H_0=a u+b v .                           \tag{10}
\]
Indeed consider the map on these two coefficient spaces given by the right side. It is injective by coprimality and \(\deg_Z v<\deg_Z a=e\). The target space of bidegree at most \((n,2e)\) has dimension \((n+1)(2e+1)\). Its \(ne\) vanishing conditions at the missed grid pairs are independent. Interpolate first in \(Z\) through the \(e\) labels of each fixed site and then in \(X\) through all sites. Every image polynomial satisfies these conditions. The source dimension is
\[
              (A+1)(e+1)+(e+2)e=(n+1)(2e+1)-ne.
\]
This proves surjectivity onto that vanishing space and hence (10), with no denominator in the scalar.

Set \(F_0=aY-b,\ S=u+vY\), and \(\partial=\partial_X+U_1\partial_Y\). Take the Wronskian
\[
                      G=(\partial F_0)S-F_0(\partial S).
\]
This is at most quadratic in \(Y\), linear in \(U_1\), with leading coefficient \(a u+b v=H_0\) on every row. The weighted degrees of \(F_0,S\) are at most \(A-1,A\) by (9)–(10). Thus \(\Delta(G)\le2A-1\), with the jet variable assigned weight \(D\). The coefficient of \(U_1\) attains \(n+D=2A-1\). The total degree in the scalar and jets is at most \(2e+1\).

At \(X=x,Y=L_x\) both \(F_0\) and \(S\) vanish identically in \(Z\). For \(S\) this follows from (10) and \(a(x,Z)\ne0\). Under \(Y=L_x+TU_1+T^2E\), each is a multiple of \(T\), and its coefficient of \(T\) equals the constant term of its derivative under \(\partial\). The order-one terms cancel, giving contact at least two. Thus \(2A>\Delta(G)\) gives strict assignment for **all** the rows to one equation with nonzero leading coefficient. Conversely, along any polynomial row of the graph \(F_0\) vanishes identically, as does its total derivative, directly checking \(G=0\). No assertion that every polynomial solution of \(G=0\) is a witness is needed.

### A divisibility test on each connected component

View the misses as edges between sites and labels. For \(e\ge2\), **each connected component has a multiple of \(e+1\) vertices on either side**. In particular \(e+1\mid n\). This proof also keeps track of the components. The numerical exclusion of equality when \(e+1\nmid n\) already follows from [the stronger apolar bound](../../../ArkLib/Research/ProximityGap/Frontier/ApolarEndpointExact.lean) at these parameters.

Work on the projective curve \(C=(a=0)\) of bidegree \((e,e)\) in \(\mathbf P^1_X\times\mathbf P^1_Z\) over the algebraic closure. No vertical or horizontal line is a component. Indeed such a line would occur in the list of \(e\) roots on every opposite fibre of our grid, including if the proposed root were at infinity. Those lists have only finite grid roots and each vertex has degree \(e<n\). The curve need not be assumed smooth. Each edge is a smooth point since the two univariate roots are simple.

For any graph component there are equally many vertices \(m\) on each side, by regularity. The products of the \(m\) linear forms cutting out its site fibres and its scalar fibres restrict to sections cutting out the same reduced divisor on \(C\), the component edges. Their ratio trivializes \(\mathcal O_C(m,-m)\). For the whole graph the site product also cuts out the same divisor as \(b\) homogenized to \((A-1,e+1)\). In fact \(b\) has no common component with \(a\) and its intersection number is \(e(A-1)+e(e+1)=ne\), already exhausted by the edges. Thus \(\mathcal O_C(e+1,-e-1)\) is trivial. The greatest common divisor \(l=\gcd(m,e+1)\) therefore gives a trivial \(\mathcal O_C(l,-l)\).

But for \(0<l<e\) this bundle has no nonzero sections. The restriction sequence for the equation \(a\) has outer groups \(H^0(\mathcal O(l,-l))=0\) and \(H^1(\mathcal O(l-e,-l-e))=0\) on the product, the second by the cohomology of the projective line since both degrees are negative. Every proper positive divisor of \(e+1\) is less than \(e\) when \(e\ge2\). This proves the assertion.

## 4. Sharp examples

Let the grid be the group \(\mu_n\), let \(t\ge2\) divide \(n\) with \(2t\le n\), and set
\[
           e=t-1,\qquad k=n-2t+2,\qquad
           E(X,Z)=X^{n-t}(X-Z).
\]
Take received lines \(L_x(Z)=E(x,Z)\) and labels \(z\in\mu_n\). Define
\[
 a=\frac{X^t-Z^t}{X-Z},\qquad b=aE-(X^n-1)=1-X^{n-t}Z^t,\qquad
 P_z=E(X,z)-(X-z)\frac{X^n-1}{X^t-z^t}.
\]
The quotient is a geometric sum with leading term \(X^{n-t}\), so \(P_z\) is a polynomial of degree at most \(n-2t+1=D\). Its misses are exactly the other \(t-1\) members of its \(t\)-power fibre, by simplicity of the roots of \(X^n-1\). The received slope \(-X^{n-t}\) has degree \(A-1>D\), so on any \(A\) sites it cannot be represented in degree at most \(D\). Thus all \(n\) labels are bad. For a direct check of (10), take \(u=E,\ v=-1\).

This proves sharpness of (2) already with \(r=1\), including the differential version. It also gives an exact first failing integer for budget \(n-1\) at these parameters. At \(e-1\) errors a noncollinear family has signed surplus at least three for unit weights and hence size at most \(n/3\). A line costs at most \(e\). Both are at most \(n-1\). Thus the first failure is \(e\). The example applies to smooth cosets by rescaling. Both bounds pass to every positive interleaving width by scalar projection for the upper count and use of one active coordinate for the construction. To project, for each chosen nonjoint support exclude the proper linear subspace of row combinations that make it joint. At most \(|F|\) proper linear subspaces over a finite field cannot cover the row space by counting nonzero vectors.

These dimensions need not be among the four prize dimensions. For example the choice \(t=n/4\) has \(k=n/2+2\). This sharpness test does not settle the production thresholds.

## 5. Checks

Run [the finite and arithmetic tests](../../../scripts/probes/probe_mca_signed_hits.py) with `python3 -B scripts/probes/probe_mca_signed_hits.py`. They test the integer comparisons, the order of the leading coefficient in §2 by independent local matrix elimination, and all ten parameter pairs of §4 with \(n\in\{4,8,16,32\}\) over 257, 65537 and the BLS scalar field. They check actual rank obstructions on the designated hit sets, both locator directions and the two polynomial identities. For \(n\le8\) they additionally test every subset in the smaller determinant at \(X=0\). The examples test the formulas and do not supply the general upper bound.
