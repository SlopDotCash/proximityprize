# Signed weak blocks and a converse for absolute values

Let $A,C$ be disjoint $N$-sets in an odd prime field, $N\ge2$ and
$4N^2\le p$. Use the [mixed ratio](paley-mixed-ratio-spectrum.md)
$Y=(a-r)(s-b)/((a-s)(r-b))$ over uniform ordered distinct
$a,r\in A$, $b,s\in C$. Put
$$
 D_\theta=N^{-1}\|(\theta(a-b))_{A\times C}\|_{\rm op},\quad
 V_\theta=\mathbb E\theta(Y),\quad
 c_\theta=J(\chi,\bar\theta)/(p-1),\quad
 P_H(y)=\sum_{\theta\in H}c_\theta\theta(y).
$$
The following statements use one fixed orientation and the original
labels.

## Signed cancellation up to a larger block size

For any $H$ consisting of frequencies with $D_\theta\le\delta$,
and any weight $W=f(a)g(r)j(b)k(s)$ with each factor of modulus at
most one,
$$
 \boxed{\quad |\mathbb E W P_H(Y)|\le
  \frac{N}{N-1}\frac{\sqrt p}{p-1}\,|H|\delta^2.\quad}              \tag{1}
$$
Thus when $\delta=p^{-\tau}$, **any** $p^{1/2+\tau}$ terms of the
weak residual save $O(p^{-\tau})$ even on every subrectangle with
the original normalization. This needs no lower exponent for $N$.
The estimate can be vacuous for $\delta<N^{-1/2}$ because of the
Frobenius norm of the matrix.

Extend characters by zero at zero. Repetitions within either side
contribute zero to the mixed numerator. Sum over all four sites,
placing the weights in
$R_{ar}=f(a)g(r)\theta(a-r)$ and $S_{bs}=j(b)k(s)\theta(s-b)$.
With $B_{ab}=\bar\theta(a-b)$ the numerator equals
$\sum_{a,r}R_{ar}(B S^\mathsf{T} B^\mathsf{T})_{ar}$.
By Frobenius Cauchy its magnitude is at most
$\|R\|_F\|S\|_F\|B\|_{\rm op}^2\le N(N-1) N^2 D_\theta^2$.
Divide by $(N)_2^2$ and use the Jacobi bound. In particular
$|V_\theta|\le N D_\theta^2/(N-1)$.

## Why absolute values have a different obstruction

For $1\le s\le p-1$ define on this same rectangle
$$
 \begin{aligned}
 L_s&=p^{-1/2}\max_{|H|\le s}\sum_{\theta\in H}|V_\theta|,\\
 A_s&=\max_{|H|\le s,\ |d_\theta|\le p^{-1/2}}
             \mathbb E\left|\sum_{\theta\in H}d_\theta\theta(Y)\right|,\\
 B_s&=\max_{|H|\le s}|\mathbb E P_H(Y)|.
 \end{aligned}
$$
Then
$$
 L_s\le A_s\le (s L_s/\sqrt p)^{1/2},\qquad
 (L_s-2/\sqrt p)/\pi\le B_s\le p L_s/(p-1).                         \tag{2}
$$
Aligning phases with $V_\theta$ gives the first lower bound.
For the upper bound use Cauchy and expand the square. For each fixed
$\phi\in H$, all $\theta/\phi$ are distinct and their absolute
correlations sum to at most $\sqrt p L_s$.
The Jacobi coefficients have magnitude $\sqrt p/(p-1)$ except at
$1,\chi$. Drop these two terms from a maximizing family for $L_s$.
For any finite set of complex numbers a subset sums to at least
$1/\pi$ of their absolute sum in magnitude: average the positive
part of the real projection over a uniform direction and keep those
terms with positive projection in a maximizing direction.
This proves the other lower bound. The last upper bound is immediate.

Now set $F=\{\theta:D_\theta>\delta\}\cup\{1,\chi\}$ and
$\rho=|F|/(p-1)$. There is a converse **even for actual Jacobi
blocks with all frequencies outside $F$**:
$$
 \max_{|H|\le s,\ H\cap F=\varnothing}\mathbb E |P_H(Y)|
                  \ge (1-\rho)L_s/\pi .                            \tag{3}
$$
Indeed translate a maximizing family for $L_s$ by a uniform character
$\psi$, then discard $\psi\theta\in F$. The expected retained
absolute mass of the original $V_\theta$ is $(1-\rho)\sqrt p L_s$.
Fix a translate achieving this, and use the same real projection
argument on $c_{\psi\theta} V_\theta$. Test the resulting block
against $\bar\psi(Y)$ to obtain (3).
For $\delta^4\ge4/N$ the [strong-character count](paley-mixed-ratio-spectrum.md)
gives $\rho\ll 1/(N^2\delta^8)+1/p$.
This exhibits why an arbitrary weight on quadruples cannot be
inserted for free in (1).

## Equivalence to counting strong matrices

Fix any sequence $N\ge p^\beta$ with fixed $\beta>0$ in the above
range and take $s=\lfloor\sqrt p\rfloor$. The following power-saving
claims, uniform over all disjoint rectangles of those sizes, are
equivalent, allowing changes to the exponent.

* $A_s$ saves a power.
* $B_s$ saves a power.
* The maximum on the left side of (3) saves a power, for any one
  fixed $\delta=p^{-\tau}$ with $0<\tau<\beta/4$.
* For some $\kappa>0$ the number of characters with
  $D_\theta\ge p^{-\kappa}$ is $O(p^{1/2-\kappa})$.

The first three follow from (2), (3), $\rho=o(1)$ and the coefficient
bound for actual blocks. The last implies a saving for $L_s$ by
separating the strong characters and using (1) term by term on the
rest.

For the converse, assume $L_s\ll p^{-\epsilon}$ uniformly. Given the
original $A,C$, put $S=A\cup C$ and randomly split $S$ into two equal
parts $A',C'$. A quadruple sampled after this split is uniform over
ordered distinct quadruples of $S$. Thus $Y$ has the same averaged law
as $X=1-Y$ by interchanging the second and third sites.
Let $D_\theta^S$ be the operator norm on $S\times S$ divided by $2N$.
Then $D_\theta^S\ge D_\theta/2$ by compression. The normalized fourth
trace is at least $(D_\theta^S)^4$ and expands as the sum of $\theta(X)$
over distinct sites divided by $(2N)^4$, plus repeated-site terms of
total magnitude at most $6/(2N)$. In particular
$$
     \mathbb E_{A',C'}\operatorname{Re} V_\theta(A',C')
                   \ge (D_\theta/2)^4-3/N
$$
whenever the right side is positive. For
$0<\kappa<\min(\beta/4,\epsilon/5)$, choose up to $s$ of the original
characters with $D_\theta\ge p^{-\kappa}$. Each contributes at least
$p^{-4\kappa}/32$ in this display for sufficiently large $p$.
By uniform control of $L_s$ the number chosen is
$O(p^{1/2-\epsilon+4\kappa})=o(s)$, proving the asserted count.

As one obstruction, a multiplicative subgroup of size
$p^{1/2+o(1)}$ cannot contain $p^{-o(1)}$ of the differences of any
such rectangles if these claims hold. Indeed averaging the normalized
matrix sum over its annihilator gives that density by orthogonality.
Since each sum has magnitude at most $D_\theta$, this would force
$p^{1/2-o(1)}$ strong characters. A common multiplicative coset is
allowed by the same proof with unit phases.

## Verification

The [matrix calculation](../../../ArkLib/Research/ProximityGap/Frontier/PaleyWeakBlock.lean)
checks the two operator estimates for a supplied matrix bound. The
[Gram calculation](../../../ArkLib/Research/ProximityGap/Frontier/PaleyBlockGram.lean)
checks the expansion, the finite mass estimate behind (2) and the
translation identity behind (3). The character specialization, phase
selection, random partition and asymptotic conclusions are written.
The [finite checks](../../../scripts/probes/probe_paley_block_equivalence.py)
test the identities and normalization on small prime fields.
