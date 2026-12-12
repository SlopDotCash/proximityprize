# Fixed entrywise weights on projective surfaces

Let $X,Y\subseteq\mathbb P^1(\mathbb F_p)$ have sizes $m,n\ge p^\beta$
for a fixed $0<\beta\le1$ and an odd prime $p$. Choose any nonzero
lifts, and write $P(x,z)=\chi(\det[\widetilde x,\widetilde z])$.
Prescribe an arbitrary complex matrix $H$ on $X\times Y$, $|H|\le1$.
For $T\in{\rm PGL}_2(\mathbb F_p)$ put
$$
       R_H(T)=\frac{\|(H(x,y)P(x,T(y)))_{X\times Y}\|_{\rm op}}
                        {\sqrt{mn}} .
$$
For each fixed $\xi>0$ and degree bound $d$, there exists $a>0$
such that for sufficiently large primes,
$$
 \begin{aligned}
 \#\{T:F(T)=0,\ R_H(T)\ge p^{-a}\}
     &\le p^{1+\xi}/\max(m,n),\\
 \#\{T:R_H(T)\ge p^{-a}\}
     &\le p^{3/2+\xi}/\max(m,n),                                   \tag{1}
 \end{aligned}
$$
for any nonzero homogeneous polynomial $F$ of degree at most $d$ in
the four matrix entries. The mask $H$ is the same for every $T$ in
the count. For instance it can be the original matrix $P(x,y)$.

These extend the [surface bound](paley-projective-surfaces.md)
and the [all-map bound](paley-surface-transfer.md#counting-all-projectivities-by-fixing-one-incidence).
For the [paired-product law](paley-paired-involutions.md) on disjoint
$N$-sets this gives a power saving on $\mathbb E R_H(h)$ whenever
$$
               N^4\max(m,n)\ge p^{1+\epsilon} .
$$
Indeed $h$ lies on the trace-zero plane. Apply the exceptional-map
mass bound there with $\xi<\epsilon$. Thus **$N\ge p^{1/5+\epsilon}$**
suffices on the original two sets even with a fixed matrix of weights.
For this application the only incidence input is
[Lewko's Theorem 1](https://arxiv.org/pdf/2609.27023#page=2).

This is a written proof. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyMaskedSurface.lean)
checks spectral sum and comparison inequalities. The
[probe](../../../scripts/probes/probe_paley_masked_surface.py) checks
the Gram identity by integer arithmetic for complex fourth-root weights.

## The incidence input

For a set $U$ of $L$ input-output pairs and a family of $R$ distinct
maps on $F=0$ we have
$$
      I(U,\mathcal R)\ll_d (LR)^{2/3}+L+R+LR/p .                    \tag{2}
$$
Use the [implicit surface argument](paley-projective-surfaces.md#incidences-and-exceptional-pairs)
from [Le Quang-Ham's Theorem 1.2](https://arxiv.org/pdf/2609.33327#page=3).
Infinite inputs and outputs cost at most two hits per map.
For involutions one can instead send $(y,z)$ to $(y+z,yz)$ on the
finite chart. Fibers have size at most two and the graphs become
distinct lines by the trace-zero formula. Then (2) follows from
the prime-field point-line bound.

For $\lambda n$ growing and $L=o(\lambda np)$ this gives
$$
  \#\{T:\#\{y:(y,T(y))\in U\}\ge\lambda n\}
    \ll_d L^2/(\lambda^3 n^3)+L/(\lambda n).                         \tag{3}
$$
Indeed absorb the terms involving $R$ linearly into $\lambda n R$.
For all projectivities, the right side need only be multiplied by
$O(L/(\lambda n))$. Pin one hit $(y,z)$ and send its coordinates
separately to infinity. The remaining maps are distinct affine maps,
so the other hits satisfy the point-line bound on a set of at most
$L$ transformed points. Sum over the pins and divide by $\lambda n$.

## The energy of projected tensors

Use probability normalization on $X$. Put $e_z=P(\cdot,z)$,
$H_y=H(\cdot,y)$ and $f_{y,z}=H_ye_z$. With integer $k\ge1$, define
vectors and diagonal operators on $L^2(X^{2k})$ by
$$
  V_y=H_y^{\otimes k}\otimes\overline{H_y}^{\otimes k},
  \quad (D_z u)(\mathbf x)=d_z(\mathbf x)u(\mathbf x),
  \quad d_z(\mathbf x)=\prod_{i=1}^{2k} e_z(x_i).
$$
For a cutoff $D\ge1$ let $\Pi$ be the spectral projection onto
eigenvalues at most $D$ of the positive operator
$C=\sum_y V_y V_y^*$. Put $g_{y,z}=D_z\Pi V_y$, $C_D=\Pi C\Pi$.
The important bound is
$$
       \sum_{y,y',z,w}|\langle g_{y,z},g_{y',w}\rangle|^2
       \ll_k pn\min(D,n)+p^2 n^2m^{-2k}.                            \tag{4}
$$
Here $y,y'\in Y$ and $z,w$ run over the projective line.

Indeed the left side, the squared Hilbert–Schmidt norm of
$\sum_z D_z C_D D_z$, is
$$
 \mathbb E_{\mathbf x,\mathbf x'}
 |C_D(\mathbf x,\mathbf x')|^2
       \left|\sum_z d_z(\mathbf x)d_z(\mathbf x')\right|^2 .        \tag{5}
$$
Kernels here integrate against uniform probability. Since
$0\preceq C_D\preceq C$, the kernel diagonal and hence the modulus
of every entry are bounded by $n$. Also
$\operatorname{tr}(C_D^2)\le\min(D,n)\operatorname{tr}(C_D)\le
n\min(D,n)$. Unless all multiplicities among the $4k$ sites are even,
the [complete character sum](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean)
in (5) is $O_k(\sqrt p)$ by removing even factors and accounting
for finitely many roots and infinity. The all-even event costs
$O_k(m^{-2k})$ by pairing positions. This proves (4).

## Finding a cutoff that works for many maps

Suppose $R_H(T)\ge\delta$. Choose a maximizing vector with
$n^{-1}\sum_y|b_{T,y}|^2=1$. Then
$$
 v_T=n^{-1}\sum_y b_{T,y} f_{y,T(y)},\qquad
 \delta\le\|v_T\|_2\le\|v_T\|_\infty\le1,\qquad
 n^{-1}\sum_y|\langle v_T,f_{y,T(y)}\rangle|^2\ge\delta^4           \tag{6}
$$
by Cauchy–Schwarz. For every such center $v$ write
$$
 S_t(v)=\{(y,z):|\langle v,f_{y,z}\rangle|\ge t\}.
$$
A complete $2r$-th moment for each $y$, $r=\lceil1/(2\beta)\rceil$,
gives $|S_t(v)|\ll_r n\sqrt p\,t^{-2r}$. Indeed on expanding the
moment in $z$, the all-even tuples contribute $O_r(pm^{-r})$ per
$y$ and all other tuples together contribute $O_r(\sqrt p)$ by the
same character estimate.

Set
$$
 \begin{gathered}
 b=\min(\beta,\xi,1)/1000,\quad Q=p^b,\quad J=\lceil4/b\rceil,
 \quad q=\lceil10/b\rceil,\quad B=\lfloor n/Q\rfloor,\\
 \alpha_i=b^2q^{i-J},\quad t_i=p^{-\alpha_i}\quad(0\le i\le J),
 \qquad a=\alpha_0/8,\quad\delta=p^{-a}.
 \end{gathered}
$$
For each $i$ delete the $(J-i)B$ largest output fibers of
$S_{t_i}(v_T)$ and call the remaining size $M_i(T)$. The numbers
increase weakly with $i$. By (6) at least $\delta^4 n/2$ graph
points lie in $S_{t_0}$ for large $p$. Injectivity means we lose
at most $JB=o(\delta^4n)$ such points. Thus $M_0\ge B$.
As $M_J\le n(p+1)$ and $Q^J\ge p^4$, for some $i<J$ we have
$M_{i+1}\le Q M_i$. Group the maps by this $i$ and a dyadic range
$M\le M_i<2M$.

Within a group set $t=t_i$, $s=t_{i+1}$. First remove the
$(J-i-1)B$ largest output fibers of $S_s(v_T)$, leaving at most
$2QM$ labels. Remove the next $B$ largest. At least $M$ labels
of $S_t(v_T)$ survive, since $M_i$ is the minimum over deletions of
that many fibers and $S_t\subseteq S_s$. Mark exactly $M$ such
labels as $L_T$. For each $(y,z)\in L_T$, at most $2QM/B$ inputs
$y'$ have $(y',z)\in S_s(v_T)$.

### Retaining correlations after truncation

Take
$$
       k=\lceil1/\alpha_{i+1}\rceil,\qquad
       D=16t^{-4k}(1+2QM/B),\qquad D_*=\min(D,n).
$$
Then $s^{4k}\le p^{-4}$, $t^{-4k}\le Q$, $m^{2k}\ge p^2$, and
$D\ll Q^3M/n$ by $M\ge B/2$. These follow from
$\alpha_{i+1}=q\alpha_i\le b^2$ and $B\asymp n/Q$.
Write $W_T=v_T^{\otimes k}\otimes\overline{v_T}^{\otimes k}$.
It has norm at most one. For each marked label
$$
 \begin{aligned}
 \langle W_T,D_zV_y\rangle&=|\langle v_T,f_{y,z}\rangle|^{2k}
                              \ge t^{2k},\\
 \langle D_z W_T,C D_zW_T\rangle
     &=\sum_{y'}|\langle v_T,f_{y',z}\rangle|^{4k}
       \le2QM/B+ns^{4k}.
 \end{aligned}
$$
Hence $\|(1-\Pi)D_zW_T\|^2\le t^{4k}/4$ by the spectral cutoff.
Moving $\Pi$ across the inner product gives
$|\langle W_T,g_{y,z}\rangle|\ge t^{2k}/2$. Orient the $M$ vectors
by unit phases so these inner products are positive. The squared norm
of their sum is at least $M^2t^{4k}/4$. By Cauchy–Schwarz,
$$
          \sum_{\ell,\ell'\in L_T}
          |\langle g_\ell,g_{\ell'}\rangle|^2\ge M^2t^{8k}/16 .     \tag{7}
$$
All maps in the group use the same projection $\Pi$.

### Multiplicity of a marked label

Fix $\ell=(y,z)$ and choose a maximal family of centers with this
mark having pairwise absolute inner products below $t^2/2$. Orient
them toward $f_{y,z}$. For $u$ centers we have
$u^2t^2\le u+u(u-1)t^2/2$, so $u\le2/t^2$.

Any map $T$ with this mark has $|\langle v_T,v_R\rangle|\ge t^2/2$
for some chosen center $v_R$. Expanding $v_T$ as in (6) gives
$n^{-1}\sum_{y'}|\langle v_R,f_{y',T(y')}\rangle|^2\ge t^4/4$.
At least $t^4 n/8$ graph points lie in $S_s(v_R)$ since $s=t^q$.
After deleting its $(J-i-1)B$ largest output fibers the remaining set
has size $L\le2QM$ and still contains at least $n/Q$ hits, since
$JB=o(t^4 n)$. It also satisfies
$$
               L\ll n\sqrt p\,p^{2rb^2}\ll n\sqrt p\,Q
                          = o(np/Q).
$$
Apply (3) with $\lambda=1/Q$ and multiply by the number of chosen
centers. On the surface the multiplicity of one label, hence also
of any ordered pair of labels, is at most
$$
                     O_d(Q^6M^2/n^3+Q^3M/n).                       \tag{8}
$$
For all maps together we have the additional factor
$O(LQ/n)=O(\sqrt p\,Q^2)$ from pinning.

## Summing over maps

For $U$ maps in one surface group, (4), (7) and (8) give
$$
        U M^2t^{8k}
        \ll (Q^6 M^2/n^3+Q^3 M/n)\,pnD_*,
$$
since $p^2 n^2m^{-2k}\le n^2\ll pnD_*$. As $t^{-8k}\le Q^2$,
$$
      U\ll pQ^8D_*/n^2 + pQ^5 D_*/M \ll pQ^8/n .
$$
The first term uses $D_*\le n$ and the second $D_*\ll Q^3M/n$.
This use of the cutoff in the second term is what allows a general
fixed mask. For all maps the analogous count is $O(p^{3/2}Q^{10}/n)$.
Summing over $O_{\beta,\xi}(\log p)$ groups costs less than the
available slack. Finally transpose and replace $T$ by its inverse.
The adjugate is a linear change of variables on the matrix entries.
The new character entries differ only by vertex signs and a global
sign, by the determinant transformation rule. The new mask is the
fixed transpose of $H$. This proves (1).

The finite probe takes four input rows, with columns that are characters
of the cyclic group of order four. Their balanced tensors are orthogonal
for distinct characters, so the cutoff is known from the column
multiplicities. The probe computes both sides of (5) in six examples
using integer real and imaginary parts.

The result still counts exceptional maps. It cannot discard the
identity, or a separate matrix $H_T$ chosen for each map. Indeed
$H_T(x,y)=P(x,T(y))$ would leave ones except on a partial matching.
The [conditioning obstruction](paley-paired-involutions.md#why-the-sample-sign-does-not-follow)
also continues to apply to the stronger estimate.
