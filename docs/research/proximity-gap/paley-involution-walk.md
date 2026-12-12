# Projective walks with independent Paley labels

The four signs of a Paley rectangle multiply to the sign of the
negative determinant of a [projective involution](paley-paired-involutions.md).
Can repeated products of the involutions distinguish their determinant
bias? A product with independent increments loses detail about which
two pairs participated. We use an alternating walk that resamples
just one pair at a time and closes the chain of labels. This retains
a nonnegative moment of the four-corner matrix. We show that a single
return probability determines that moment to arbitrary power accuracy.

The key estimate is valid even with an arbitrary bounded factor
depending jointly on all four inputs. Its proof fixes one column
label and uses two successive averages over the row labels. The
first row gives a dilation. The second places that dilation at
a varying center. This is where primeness of the field enters.

These are written results. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyInvolutionWalk.lean)
checks six algebraic identities and injectivity statements used
below. The [exact probe](../../../scripts/probes/probe_paley_involution_walk.py)
checks the relative maps, products of unipotents, crossed transport,
determinant trace and return comparisons on finite groups.
The required sharp upper bound for returns is open.

## Statement

Let $0<\epsilon<1$ be fixed and $p$ a sufficiently large odd prime.
Let $U,V\subset\mathbb F_p$ be disjoint of sizes $m,n\ge p^\epsilon$.
Use probability normalization on the two spaces
$$
 \mathcal A=\{(a,b)\in U^2:a\ne b\},\qquad
 \mathcal C=V^2 .
$$
Write $h_{A,C}$ for the projectivity exchanging the two members of
$A$ and also the two of $C$, with repeats in $C$ interpreted as
a fixed point. Put $G={\rm PGL}_2(\mathbb F_p)$,
$N={\rm PSL}_2(\mathbb F_p)$ and $\sigma(g)=\chi(\det g)$.
The latter is well-defined, with kernel $N$.

**Operator bound.** For any finite dimensional unitary representation
$\rho$ of $G$ with no $N$-invariant vectors and any $|w_{A,C}|\le1$,
let
$$
     (T_{\rho,w}Y)_A=\mathbb E_C w_{A,C}\rho(h_{A,C})Y_C .
$$
On the corresponding vector-valued $L^2$ spaces,
$$
                       \|T_{\rho,w}\|\ll_\epsilon p^{-\delta}       \tag{1}
$$
for some $\delta(\epsilon)>0$. Equivalently, for unit $L^2$ families
$X_A,Y_C$, the mean of $|\langle X_A,\rho(h_{A,C})Y_C\rangle|$ is
$\ll_\epsilon p^{-\delta}$, by choosing phases entrywise.
The estimates concern unitary actions. Converting an unnormalized
character kernel to such an action can incur a factor $\sqrt p$.

**Return formula.** Define the probability-normalized scalar kernel
$$
 K(A,C)=\chi((a-c)(a-d)(b-c)(b-d))=\chi(-1)\sigma(h_{A,C}).
$$
Draw $k$ row pairs and $k$ column pairs independently, put
$A_{k+1}=A_1$ and form, in the displayed order,
$$
 W_k=\prod_{i=1}^k h_{A_i,C_i} h_{A_{i+1},C_i}.
$$
For every fixed $D>0$ and all sufficiently large fixed
$k=k(\epsilon,D)$, uniformly in $g\in G$,
$$
 |G|\Pr(W_k=g)
     =1+\sigma(g)\operatorname{Tr}((KK^*)^k)+O_{\epsilon,k}(p^{-D}),
 \qquad |G|=p(p^2-1).                                              \tag{2}
$$
In particular one can test the identity without using any signs.
A uniform bound by $1+O(p^{-\gamma})$ on $|G|\Pr(W_k=1)$ for some
$\gamma>0$ at every such size scale would prove Paley discrepancy.
We give the quantitative implications below.

## A dilation estimate

In a unitary representation of the affine group with no translation
invariants, write $D_\nu=\sum_{u\ne0}\nu(u)\rho(x\mapsto ux)$ and
$T_t=\rho(x\mapsto x+t)$. Suppose $\nu,\omega$ are complex measures
dominated in modulus by probabilities with maximum atom at most
$p^{-\alpha}$ for fixed $0<\alpha<1$. Then for $t\ne0$,
$$
                       \|D_\nu T_t D_\omega\|\ll_\alpha p^{-\kappa}
                                                                      \tag{3}
$$
for some $\kappa(\alpha)>0$. The estimate permits unrelated
measures and arbitrary phases.

Indeed the translation eigenspaces are indexed by nonzero additive
frequencies. Dilations permute them freely and transitively. Identify
each with the space at frequency one by the unique dilation. We
obtain copies of the action on the nonzero frequencies in which
$T_t$ multiplies by $e_p(t\xi)=\exp(2\pi i t\xi/p)$ and dilations
act by permutations. We can invert measures as needed to write a
dilation average as $f(\xi)\mapsto\sum_a\lambda(a)f(\xi/a)$.

Choose a power of two $q\ge 4/\alpha$. Every multiplicative
convolution $\Lambda$ of $q$ probabilities with this atom bound
satisfies
$$
 \|\Lambda\|_\infty\le p^{-\alpha},\qquad
 \sup_{\xi\ne0}|\sum_x\Lambda(x)e_p(\xi x)|\le p^{-\tau}
$$
for some $\tau>0$. The second assertion follows from
[Bourgain, Theorem A](https://www.math.ias.edu/files/avi/Bourgain_expon2.pdf#page=1).
Each probability is a mixture of uniform laws on sets of size
$\lfloor p^{\alpha/2}\rfloor$. This follows by taking extreme points
of the simplex with atom cap $1/\lfloor p^{\alpha/2}\rfloor$, as
two partially filled coordinates permit a perturbation. The individual
sizes and their product meet the theorem with parameter $\alpha/4$,
and the frequency can be absorbed into one factor.

First take the two dilation measures dominated by such convolutions
$\Lambda_1,\Lambda_2$. In the bilinear form on the nonzero
frequencies, change variables $\xi=yab$. Up to factors of modulus
at most one depending on $a$ and $b$ separately, it becomes
$$
        \sum_{y\ne0}\mathbb E_{a\sim\Lambda_1,b\sim\Lambda_2}
          e_p(tyab)f(yb)\overline{g(ya)}.
$$
Here we moved the left dilation to the other side by adjunction,
using that inversion preserves the convolution hypotheses.
For each $y$, the kernel $e_p(tyab)$ between the two probability
spaces has Gram kernel on $b,b'$ equal to
$\mathbb E_a e_p(tya(b-b'))$. Its absolute row and column sums
with respect to $\Lambda_2$ are at most $p^{-\alpha}+p^{-\tau}$.
The norm of the original kernel is therefore at most the square
root of this bound. Sum in $y$ by Cauchy–Schwarz, using that scaling
permutes the nonzero frequencies.

To descend to the original measures, $C=D_\nu$ and $E=D_\omega$
are normal. Their unitary polar factors can be placed on the
outside, so $\|CT_tE\|=\||C|T_t|E|\|$. For positive semidefinite
$P,Q$,
$$
 \|PQ\|^2=\|QP^2Q\|=\operatorname{spr}(P^2Q^2)\le\|P^2Q^2\|.
$$
The middle equality uses the common nonzero eigenvalues of $AB$
and $BA$. Iterate with $P=|C|$, $Q=T_t|E|T_{-t}$ to obtain
$\|CT_tE\|^q\le\||C|^q T_t|E|^q\|$. The measures for
$|C|^q=(C^*C)^{q/2}$ and $|E|^q$ are dominated by the convolutions
just considered. This proves (3).

Over a square field dilations uniform on the multiplicative group
of the square-root subfield and a nonzero translation in that
subfield preserve its centered indicator. There the analogue of
(3) has norm one.

## Conditioning on one column label

Fix $c$ and send it to infinity. Keep the letters $a,b,d,e$ for
transformed finite labels. Write $P_c$ for the projection onto the
translation invariants in this chart. The affine group normalizes
the translations and so commutes with this projection.

For $d\ne c$,
$$
 h_{ab,\infty d}(x)=d+\frac{(a-d)(b-d)}{x-d}
        =L_{ab,d}J_d(x),\qquad
 J_d(x)=1/(x-d),\quad L_{ab,d}(z)=d+(a-d)(b-d)z.
$$
Absorb $J_d$ into the column vector. Write $T_c$ for the conditional
operator averaging over $d\ne c$ with probability normalization.
In $T_c^*(I-P_c)T_c$ each diagonal block has norm at most one before
column averaging. For $d\ne e$ the block is the weighted average over
$a\ne b$ of the action on the complement of $P_c$ of
$$
 \begin{aligned}
 L_{ab,d}^{-1}L_{ab,e}(z)
   &=\frac{(a-e)(b-e)z+e-d}{(a-d)(b-d)}\\
   &=\frac{1}{b-d}+
       \frac{a-e}{a-d}\left(\frac{(b-e)z-1}{b-d}\right).             \tag{4}
 \end{aligned}
$$
For fixed $b$ the dilation $(a-e)/(a-d)$ takes $m-1$ distinct
nonzero values as $a$ varies. The affine action in parentheses is
a fixed unitary $R_b$. The translations $t_b=1/(b-d)$ are distinct.
Thus the block is $\mathbb E_b B_b$ with
$B_b=T_{t_b}D_{\nu_b}R_b$, each measure dominated by a uniform
probability on $m-1$ points, including the mask factors in $\nu_b$.
For $b\ne b'$ equation (3) with $\alpha=\epsilon/2$ gives
$\|B_b^* B_{b'}\|\ll p^{-\kappa}$ since $t_{b'}-t_b\ne0$.
Expanding the square bounds the squared block norm by
$1/m+O(p^{-\kappa})$. Taking absolute block row and column sums gives
$$
 \|(I-P_c)T_c\|^2\le
     1/(n-1)+O((1/m+p^{-\kappa})^{1/2}).                           \tag{5}
$$

## Combining the charts

For distinct $c,e$ send them to infinity and zero. The two
translation groups become the upper and lower unipotent groups.
Three independent uniform elements in upper, lower, upper order
have product lifting to
$$
      \begin{pmatrix}1+xy&x+z+xyz\\ y&1+yz\end{pmatrix}.
$$
Conditional on $y\ne0$, this is uniform among determinant-one
matrices with nonzero lower left entry. Indeed the lower left
entry determines $y$, then the diagonal determines $x,z$.
Upper triangular matrices form a fraction $1/(p+1)$ of
$\mathrm{SL}_2(\mathbb F_p)$. Thus the law is within $O(1/p)$ in
total variation of uniform on passing to $N$. Its average in the
representation is $P_cP_eP_c$, whereas the uniform average vanishes.
It follows that $\|P_cP_e\|\ll p^{-1/2}$.

For vectors $Z_c$ in the respective ranges, allowing an additional
row-pair index, expand the squared norm and bound mixed terms using
this estimate to get
$$
 \|\mathbb E_c Z_c\|^2\ll(1/n+p^{-1/2})\mathbb E_c\|Z_c\|^2.
$$
Apply this to $Z_c=P_c T_cY_{c,\cdot}$. Each $T_c$ is a contraction
by Jensen. Use (5) and Cauchy–Schwarz on the complementary parts.
Restricting to $d\ne c$ increases the normalized input norm by at
most $\sqrt{n/(n-1)}$. The omitted repeats in the full average
cost at most $n^{-1/2}$ by Cauchy–Schwarz. This proves (1).

## The return calculation

Take mask one and write $T=T_{\rho,1}$. Including the row index
in the right hand trace, matrix multiplication gives exactly
$$
 \mathbb E\operatorname{tr}\rho(g^{-1}W_k)
       =\operatorname{Tr}\big((I\otimes\rho(g^{-1}))(TT^*)^k\big).
$$
Indeed the blocks in $TT^*$ share a column pair and every $h$ is its
own inverse. In the regular representation the left side is
$|G|\Pr(W_k=g)$. The $N$-invariants are the constant and determinant
character lines. The first contributes one and the second contributes
$\sigma(g)\operatorname{Tr}((KK^*)^k)$ since its kernel is $\chi(-1)K$.

On their orthogonal complement the absolute contribution is at most
$$
  \operatorname{Tr}((TT^*)^k)
     \le \|T\|^{2k-2}\|T\|_{\rm HS}^2
     \le |G|(C_\epsilon p^{-\delta})^{2k-2}.
$$
The bound on the absolute trace follows by diagonalizing the
positive factor and bounding unitary diagonal entries by one.
The squared Hilbert–Schmidt norm is the dimension of the
representation because the blocks before averaging are unitary.
Taking $(2k-2)\delta>D+3$ proves (2).

Two consequences are exact even at finite size. Write
$L=\operatorname{Tr}((KK^*)^k)$. The remainder
$E(g)=|G|\Pr(W_k=g)-1-\sigma(g)L$ satisfies $|E(g)|\le E(1)$.
Also
$$
 \left|\mathbb E\#\{x\in G:x^2=W_k\}-1-L\right|\le E(1).
$$
For the latter, average over all squares $x^2$ with multiplicity,
using $\sigma(x^2)=1$. Thus at the depth in (2) an upper bound of
$1+O(p^{-\gamma})$ on the **expected number of square roots** is
another sufficient test. Both use just group multiplication and
equality.

## What a sharp count would give

Write $M_{ac}=\chi(a-c)$ and $\Delta=|\mathbb E_{a,c}M_{ac}|$.
Averaging $K$ before deleting $a=b$ gives a mean of squared row
correlations at least $\Delta^4$ by two applications of Jensen.
The deleted diagonal has value one. Testing on constant vectors
and taking the largest singular value gives
$$
   \left(\frac{m\Delta^4-1}{m-1}\right)_+^{2k}\le L
       \le\|K\|^{2k-2}
       \le\left(\sqrt{\frac{m}{m-1}}\frac{\|M\|_{\rm op}}{\sqrt{mn}}\right)^{2k-2}.
$$
The middle bound uses $\|K\|_{\rm HS}=1$. For the last one fix
$a,c$ in the bilinear form of $K$. The signs depending on only
$b$ or only $d$ can be absorbed into the weights. The matrix in
$b,d$ is $M$ with one row deleted. Apply the spectral bound and
average the two input norms by Cauchy–Schwarz.

In particular $|G|\Pr(W_k=1)\le1+O(p^{-\gamma})$ implies
$\Delta\ll p^{-\epsilon/4}+p^{-\gamma/(8k)}$ just by positivity
of $E(1)$. Disjoint sets suffice for the unrestricted conclusion.
Randomly partition the field into two colors and take the first
set in color one and the second in color two. Each off-diagonal
term survives with probability $1/4$ and the diagonal is zero.
A restriction smaller than $p^{\epsilon/2}$ on either side costs
$O(p^{-\epsilon/2})$ relative to the original area.

Conversely a uniform power saving on rectangles at every fixed
positive exponent gives one for $\|M\|_{\rm op}/\sqrt{mn}$.
On probability-normalized real unit vectors truncate both
at $p^\lambda$, with $L^1$ tail at most $p^{-\lambda}$ each.
Layering the truncated vectors into signed indicators costs
$4p^{2\lambda}$ times the maximum subrectangle sum in absolute
value divided by $mn$. This maximum is power saving by the same
small-set estimate and discrepancy at exponent $\epsilon/2$.
Choose $\lambda$ small enough. Equation (2) now gives the sharp
return bound at sufficiently large fixed depth. Without such a
hypothesis the estimate allows a leading constant of two.

## Why the pairing matters

Regroup the indices as $(a,c)$ versus $(b,d)$. Write
$Q_{ac}(z)=(z-a)/(z-c)$. The pair equations give
$$
 Q_{ac}(h_{ab,cd}z)=\frac{d-a}{b-c}Q_{bd}(z).
$$
Set $F_{ac}(z)=\chi(a-c)\chi(Q_{ac}(z))/\sqrt{p-1}$, extending the
character by zero at infinity. These are mean-zero unit vectors
for counting measure on the projective line. In the permutation
action the inner product of $F_{ac}$ with $\rho(h_{ab,cd})F_{bd}$
is exactly $\chi(-1)K(A,C)$, also for repeated columns.
Its absolute value is always one. Thus the regrouped version of
(1) fails on a representation with no $N$-invariants. The original
pairing in (1) allows all bounded masks, including a normalized
[change of sampling law](paley-paired-marginals.md) that forces a
constant determinant sign. Its power saving alone cannot control
the two one-dimensional contributions in (2).
