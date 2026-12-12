# Involutions sampled from the two sides of a Paley rectangle

Let $U,V$ be disjoint $n$-sets in an odd prime field, $2\le n\le\sqrt p$.
Take a uniform ordered **distinct** pair $a,b\in U$ and independent
uniform $c,d\in V$, allowing $c=d$. There is a unique projective
involution $h$ swapping $a,b$ and swapping $c,d$, fixing $c$ if $c=d$.

For two prescribed finite test sets $X,Y$, put
$$
 D_H(h)=
 \frac{\|(H(x,y)\chi(\det[\widetilde x,h\widetilde y]))_{X\times Y}
               \|_{\rm op}}{\sqrt{|X||Y|}},
 \qquad \widetilde t=(t,1)^\top ,
$$
where $H$ is a prescribed complex matrix with entries of modulus at
most one. The choice of matrix representative of $h$ only changes
a global sign. Write $D_1$ for the case of unit entries. Suppose
$\min(|X|,|Y|)\ge p^\beta$ with fixed $\beta>0$.
For each fixed $\epsilon>0$ there is $\delta>0$ depending only on
$\epsilon,\beta$ such that
$$
 \begin{array}{ll}
 \mathbb E D_1(h)\ll p^{-\delta}
       &\text{if }n^4\max(|X|,|Y|)\ge p^{1+\epsilon},\\
 \mathbb E D_H(h)\ll p^{-\delta}
       &\text{if }n^4\ge p^{1+\epsilon}.
 \end{array}                                                     \tag{1}
$$
The test sets can be the original $U,V$. This gives thresholds
$n\ge p^{1/5+\epsilon}$ and $n\ge p^{1/4+\epsilon}$ respectively.
The [spectral truncation argument](paley-masked-surface.md) improves
the second threshold to the first one, allowing arbitrary fixed $H$
under $n^4\max(|X|,|Y|)\ge p^{1+\epsilon}$. We retain the direct
two-column proof below for comparison.

In both cases one can choose the two vertex weights after seeing
the entire sample. Arbitrary extra scalar weights of modulus at
most one, including the four-corner sign of the sample, are allowed.

These are written bounds. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairedInvolutions.lean)
checks the pair equations, negative determinant, exchange and squaring
identities, kernel formula and an exceptional-set inequality.
The [finite probe](../../../scripts/probes/probe_paley_paired_involutions.py)
checks these maps, including vertical lines and repeated inputs.

## Which sign is left to estimate?

In the [paired-products construction](paley-paired-products.md) write
$$
 C=c+d-a-b,\quad A=cd-ab,\quad B=Cab-A(a+b),\qquad
 h=\begin{pmatrix} A&B\\ C&-A\end{pmatrix}.
$$
The line $CT=AS+B$ through the two points $(a+b,ab)$ and $(c+d,cd)$
also handles $C=0$. In general the pair $(x+y,xy)$ lies on the line
exactly when $h(x)=y$ for finite $x,y$, since
$$
 \det[\widetilde x,h\widetilde y]=Cxy-A(x+y)-B .
$$
Indeed
$$
 h^2=(A^2+BC)I,\qquad -\det h=A^2+BC=(c-a)(d-a)(c-b)(d-b)\ne0 .
$$
This proves existence. Uniqueness follows since the images of three
distinct inputs $a,b,c$ are prescribed. The earlier product label
$y=(cd-ab)/(c+d-a-b)$ is $h(\infty)$ in the projective line.

Write $\eta(h)=\chi(-\det h)$, independent of the representative.
It is the number of rational fixed points of $h$ minus one, by the
two eigenvalues over the algebraic closure. In particular the vertical
case has sign $+1$. The [box inequality](paley-paired-products.md#the-rectangle-and-the-row)
for the original bias $\Delta$ becomes
$$
                  \mathbb E\eta(h)\ge\frac{n\Delta^4-1}{n-1}.       \tag{2}
$$
The expectation in (2) is over the sampled involution, with all its
multiplicities. The sign is constant over all draws on a given line.

## How much probability can exceptional maps carry?

Use the union of the two pair sets as in the
[uniform deletion bound](paley-paired-products.md#a-uniform-deletion-bound).
For a line $\ell$ containing $i$ points from the first pair set and
$j$ from the second, put $k_\ell=i+j$. At most $4ij\le k_\ell^2$
ordered draws give this line. The bound there from
[Lewko's Theorem 1](https://arxiv.org/pdf/2609.27023#page=2) gives
at most $512 n^4/t^3$ lines with $k_\ell\ge t$ for $t\ge2$, with
$k_\ell\le 2n$. Thus
$$
                  \sum_{k_\ell\ge2} k_\ell^3\ll n^4\log(2n)
$$
by summing over dyadic ranges. Any $R$ exceptional maps give at most
$R$ lines. By Hölder, dividing the bound on the sum of their squared
occupancies by $n^3(n-1)$ gives
$$
       \Pr(h\text{ exceptional})
         \ll (R/n^4)^{1/3}\log(2n)^{2/3}.                          \tag{3}
$$
Equivalently apply the Lean cutoff inequality
$T\sum \mathrm{draws}\le RT^3+\sum k_\ell^3$ at
$T=(n^4\log(2n)/R)^{1/3}$ when $R>0$.

For any small fixed $\xi>0$, the
[projective surface estimate](paley-projective-surfaces.md) on the
trace-zero plane gives at most $p^{1+\xi}/\max(|X|,|Y|)$ maps with
$D_1(h)\ge p^{-\alpha}$ for a sufficiently small $\alpha>0$.
It uses [Le Quang-Ham's two-parameter incidence bound](https://arxiv.org/pdf/2609.33327#page=3).
We can reduce $\beta$ to at most $1/2$ as required there.
Take $\xi<\min(\epsilon,\beta)$ in (3) and use $D_1\le1$ to get the
first part of (1).

## A fixed matrix of entrywise weights

Here is a second calculation independent of the surface estimate.
Set $m=|X|$, $l=|Y|$, $r=\lceil1/\beta\rceil$. For fixed distinct
$y,z\in Y$ let $G_h(y,z)$ denote the normalized inner product of
the corresponding columns of the matrix defining $D_H$. We claim
$$
                 \sum_h|G_h(y,z)|^{2r}\ll_r p,                     \tag{4}
$$
where the sum is over all projective involutions, counted once each.

There are $O(p)$ maps with an infinite image of $y$ or $z$, or
swapping $y,z$, since each condition imposes a nontrivial linear
equation on the projective plane of trace-zero matrices. Outside
these cases the ordered pair $(u,v)=(h(y),h(z))$ determines $h$.
Indeed its action on the two images is also prescribed, giving
at least three distinct inputs, except when both $y$ and $z$ are
fixed. In that case the unique nonidentity involution is conjugate
to $t\mapsto-t$ with these fixed points sent to zero and infinity.

Put $w_x=\overline{H(x,y)}H(x,z)$. Up to column signs the inner
product is $m^{-1}\sum_X w_x\chi((x-u)(x-v))$. Sum its $2r$-th
absolute power over all finite $u,v$. On expanding in rows, a tuple
$\mathbf x$ contributes at most $m^{-2r}$ times
$$
      \left|\sum_{u\in\mathbb F_p}\chi\left(\prod_i(x_i-u)\right)\right|^2 .
$$
There are $O_r(m^r)$ tuples with all multiplicities even, each costing
at most $p^2$ before normalization. For all others the
[Weil character bound](https://arxiv.org/pdf/2610.27510#page=7)
on the squarefree odd part, allowing $2r$ root corrections, gives
$O_r(p)$ after squaring. This proves (4) since $p^2m^{-r}\le p$.

The Gram bound gives
$$
 D_H(h)^2\le l^{-1}+
    \left(l^{-2}\sum_{y\ne z}|G_h(y,z)|^{2r}\right)^{1/(2r)} .
$$
Choose $0<2\alpha<\beta$ with $4r\alpha<\epsilon$. Summing (4) over
pairs and applying Markov shows that at most $O_r(p^{1+4r\alpha})$
maps have $D_H(h)\ge p^{-\alpha}$. Use (3) to conclude.

## Why the sample sign does not follow

For every sampled $h$, one can take the two test points to be the
original anchors $a,b$. Then $h(b)=a$ and the determinant kernel at
that entry is zero. On the other hand the sign $\eta(h)$ is always
nonzero. To read it from a matrix of evaluations requires using the
relations between entries. For example for every finite $x$,
$$
 Cx^2-2Ax-B=\det[\widetilde x,h\widetilde x]
$$
and the number of zeros on the projective line recovers $\eta(h)$
exactly. A normalized operator bound on the full rectangle cannot
by itself count one or two zeros on its diagonal.

There is a direct limitation to deductions using just (1) and (3).
Condition the sampling law on the more probable value of $\eta$.
All bounds on expectations of nonnegative tests, including (1) and
(3), still hold with constants at most doubled. The conditional sign
now has absolute mean one. This conditioning need not be realizable
by independent draws from two sets. A proof from these projections
must also use a property of that original sampling law which does
not survive conditioning.
