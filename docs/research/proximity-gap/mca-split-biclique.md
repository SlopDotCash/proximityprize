# Conditioning the fully split families on physical hits

This written argument uses the [BLS half-rate scalar pencil test](mca-bls-half-pencil.md) and an [exact check of the constants](../../../scripts/probes/probe_mca_split_biclique.py). Thus \(q\) is the BLS scalar prime, \(n=2^{30}\), \(k=n/2\), \(d=k-1\), \(t=553650438\), \(B=\lfloor q/2^{128}\rfloor\), \(R=B+56921200\). Assume a safe point with this list size. The agreement threshold is exactly \(t\). Let \(s=t/n\), let \(\Delta\) count excess true hits above \(Rt\), and put \(\delta=\Delta/R\). The preceding estimates give \(\delta<0.118\), at least \(M\ge0.882R\) exact-hit rows, and complete-edge density greater than 0.879 among them. For a complete edge the difference has exactly \(d\) distinct finite roots, each a common physical hit or an external equality assigned to the edge by a spanning forest.

## Conditioned extraction

One can impose two extra requirements on the anchors and common neighbors.

1. At **every** physical site at least one anchor hits and at least one anchor misses.
2. For each retained common neighbor, the external roots of its differences against all the anchors are pairwise disjoint.

These requirements hold simultaneously for the following sizes, with separate choices in each row.

| Anchors | Common neighbors at least |
|---:|---:|
| 128 | \(2^{102}\) |
| 256 | \(2^{79}\) |
| 384 | \(2^{55}\) |

To see the first condition, let \(m_x\) count all true hits at site \(x\) and let \(p_x\) be the fraction of exact-hit rows hitting there. With \(\Lambda\) the last pair slack, counting every true hit and expanding around \(s\) gives
\[
 \sum_x(m_x/R-s)^2\le (2\Lambda+n/4)/R^2-(2s-1/R)\delta
 <0.120786-(2s-1/R)\delta .
\]
If \(\max(p_x,1-p_x)\ge z\), then \(|m_x/R-s|\ge z(1-\delta)-s\) for the cutoffs below, since \(s\ge1/2\). At \(z=0.864\) there are no such sites, at 0.780 at most one, and at 0.650 at most 36. For the first two cutoffs, with \(c=1,2\) respectively, expand \(c(z(1-\delta)-s)^2\). Its constant term exceeds 0.120786 and the negative linear term is smaller in magnitude than \((2s-1/R)\delta\). At the third cutoff use \(37(0.882z-s)^2>0.120786\).

For \(a\) independent uniform anchors sampled with replacement, the probability of unanimity at a site is \(p_x^a+(1-p_x)^a\le\max(p_x,1-p_x)^{a-1}\). Therefore the probability of any unanimous column is at most
\[
 U_a=0.864^{a-1}+36\cdot0.780^{a-1}+n\cdot0.650^{a-1}.
\]
Subtracting this event and repetitions from the degree-moment argument leaves some distinct, nonunanimous anchors with at least
\[
 M\big[(0.879(1-1/M))^a-U_a\big]-\binom a2
\]
common neighbors. The bracket is positive and increasing for the sizes used here.

For any pair of anchors and any external point at which they coincide, at most one common neighbor can share that value. Two such neighbors would give a four-cycle in the assigned forest. Each anchor pair has at most \(d\) possible points. Removing at most \(d\binom a2\) neighbors gives the second condition. The checker verifies that both deductions fit in the table.

In particular write \(c_x\) for the anchor hit counts, \(S_g\) for the exact hits of a retained neighbor, and \(E=\prod_{z\notin D}(X-z)\) for the external locator. We obtain a simultaneous divisibility statement
\[
 1\le c_x<a,\qquad
 \frac{\prod_{f\text{ anchor}}(g-f)}
      {\prod_{x\in S_g}(X-x)^{c_x}}\ \mid\ E
 \quad\text{for every retained }g.
\]
At a physical site the numerator has precisely the indicated multiplicity by completeness. Externally all remaining roots are simple by the second condition.

## What unconditioned polynomial splitting cannot prove

Here are actual polynomials over the same prime field. They satisfy complete splitting and the external forest condition across a very large bipartite family. They are **not** a list at the required agreement. In particular this construction does not supply a counterexample to an MCA transfer theorem.

Take either \(m=2^{29}\) and \(H=1\), or \(m=2^{28}\) and \(H\) the monic locator of any chosen \(2^{28}\) physical sites. For distinct parameters choose
\[
 f_b(X)=H(X)((X-b)^m-X^m).
\]
Every pair difference has degree \(d\). Apart from the roots of \(H\), its \(m-1\) roots are
\[
 (b-\zeta c)/(1-\zeta),\qquad \zeta\in\mu_m\setminus\{1\},
\]
distinct since \(b\ne c\). This uses \(m\mid q-1\).

We can select \(a=500\) anchors followed by \(b_0=2^{128}\) neighbors. Require every nonfixed root of every pair to avoid the physical domain. Also require all nonfixed roots for edges having an anchor endpoint to be pairwise disjoint across such edges. At each step exclude earlier parameters and forbid coincidence of the unmultiplied powers with any earlier row at any physical site, including each fixed root. This costs at most \((a+b_0)(1+n(m-1))\) choices. For each earlier anchor, forbid every already-used nonfixed anchor-edge root as a root of the new difference with that anchor. This costs at most \(a(m-1)^2(\binom a2+ab_0)\) more. Both counts follow by solving the displayed affine root equation for the new parameter. Two new edges to different anchors cannot collide at a new point, since that would already be a root for the two anchors. The sum of forbidden counts is below \(q\).

The second construction has even the pairwise common hit lower bound \(2t-n=33559052\) on taking center zero at the fixed roots. All pairs share \(2^{28}\) such hits. Yet outside those roots at most one row can hit at each site. Thus merely imposing the minimum overlap without imposing individual hit sets still leaves fully split configurations. The first construction has every cross product dividing the external locator, without any physical roots.

## Two restrictions on proposed shifted-power constructions

First consider the unpadded family \((X-b)^m-X^m\), \(m=2^{29}\), even without the greedy separation. On a smooth domain any two distinct members can agree on at most **4,191,232** physical sites. This is already below \(2t-n\).

Indeed write the domain equation as \(X^n=\rho\) with \(\rho\ne0\). Write \(U=X-b,V=X-c\) with \(b\ne c\), swapping them to ensure \(b\ne0\). Consider a linear combination of
\[
 X^{i+nj}U^{m\ell}V^{m(C-1-\ell)},\qquad
 0\le i<A,\quad 0\le j<B_0,\quad 0\le\ell<C
\]
with \((A,B_0,C,r)=(2^{19},2^{10},2^{11},2^{19})\). The displayed polynomials are independent. At the least index \(\ell\) with a nonzero coefficient block, the sparse polynomial in \(X\) has order at \(b\) less than \(AB_0\le m\). Its first \(AB_0\) derivative conditions have invertible matrix by the falling-factorial Vandermonde determinant on the distinct exponents below \(q\), and \(b\ne0\). Since \(V(b)\ne0\), this least block cannot be canceled by higher blocks.

Let \(T=XUV\). For each monomial \(M\), the polynomial \(T^j M^{(j)}/M\) has degree at most \(2j\), by induction using \(TM'/M\) of degree at most two. At a solution of \(X^n=\rho, U^m=V^m\), all three factors of \(T\) are nonzero. After dividing by \(V^{m(C-1)}\), the scaled derivative of order \(j\) reduces at solutions to a polynomial of degree at most \(A-1+2j\). Thus imposing vanishing on every solution through order \(r-1\) costs at most \(r(A+r-1)<AB_0C\) linear conditions. A nonzero combination exists. Its degree is at most \(A-1+n(B_0-1)+m(C-1)=2197413167103\). Each solution contributes multiplicity at least \(r\) since \(r<q\) in this prime field. Division gives the claimed cap.

Second, large common-neighbor sets cannot even be contained in the following broader family. Suppose distinct rows take the form \(C_0+H L_i^m\), with fixed polynomials \(C_0,H\), \(H\ne0\), \(m\ge2\), and all \(L_i\) in one \(v\)-dimensional space of polynomials of degree at most \(r\). Allow coefficients in an algebraic closure and require \(\deg H+mr\le k\) and \(m<q\). The degree cap allows cancellation of the leading term. This includes row-specific scalar multiples inside the power after extending scalars.

Each row has at least \(u=t-\deg H\) hits off the zeros of \(H\). There are at least \((u-r)^v\) ordered independent hit evaluations per row. Indeed at each stage before spanning the dual a nonzero polynomial in the space annihilates the previous sites. At most \(r\) candidate sites annihilate that polynomial. For each independent tuple the values of \(L_i\) are fixed up to \(m\)-th roots of unity, giving at most \(m^{v-1}\) distinct powered rows after quotienting by common scaling. If all values vanish the only possible polynomial is zero. As \(u-r\ge t-k+(m-1)r\) and \(r\ge1\) for \(v\ge2\), the number of rows is at most
\[
 \frac n{u-r}\left(\frac{mn}{u-r}\right)^{v-1}
 <64(2n)^{v-1}.
\]
The bound for \(v=1\) uses just its first factor. This excludes \(v\le4\) for the \(2^{102}\) neighbors and \(v\le3\) for the \(2^{79}\) neighbors. It does not classify arbitrary completely split families. The simultaneous divisibility problem with all the physical incidence conditions remains open.


## A fixed radius with smaller pair slack

At 476241586 errors put \(t=597500238\) and \(R=B+46276840\). Under safety and existence of such a scalar list the pair slack is nonnegative, less than \(5.65\cdot10^{-9}R^2\), and negative if \(R\) increases by one. Fewer than \(11\cdot10^{-9}R\) rows have excess hits. Among exact rows each column's hit frequency lies in \((0.4,0.6)\), by the same variance bound with square root less than \(0.00011\) and the negligible loss on omitting surplus rows. The mean normalized complete degree is greater than \(1-12\cdot10^{-9}\).

Here one may take \(a=n\). Splitting the factors into 64 equal blocks and applying Bernoulli gives
\[
 (1-12\cdot10^{-9})^n\ge(1-12\cdot10^{-9}n/64)^{64}>2^{-21}.
\]
The unanimity probability is below \(n(3/5)^{256}<2^{-100}\). The checker verifies that even after deducting \((1+d)\binom n2\) for repeats and cleaning, over \(2^{105}\) exact common neighbors remain. A [conflict graph argument](mca-disjoint.md) strengthens this to **one squarefree product over the entire rectangle**. All of these are necessary conditions at a fixed test radius.
