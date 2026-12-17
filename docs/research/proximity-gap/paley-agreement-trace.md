# Comparing two rows before bounding the fourth trace

Let $p$ run through odd primes, $A,B\subseteq\mathbb F_p$, $m=|A|$,
$n=|B|$ and $M_{ij}=\chi(i-j)$ for $i\in A,\ j\in B$. Allow overlap.
If $\min(m,n)\to\infty$ and $\liminf mn/p\ge1$, then
$$
          \limsup\frac{\operatorname{tr}((MM^\top)^2)}{m^2n^2}
          \le 0.638 .                                                 \tag{1}
$$
In particular for $p\equiv1\bmod4$ and a principal set of size
$(1+o(1))\sqrt p$, the [four-site identity](paley-four-site-rank.md)
bounds the proportion of singular ternary minors by $0.7285+o(1)$.

This is a written argument with some [Lean steps](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAgreementTrace.lean).
It improves the [prefix estimate](paley-prefix-operator.md) in this
range. The improvement comes from using the actual sets on which two
rows agree as the supports for the estimates in the other orientation.
The third row then measures the cost of nearly saturating those estimates.

## Input for signed indicators

First take $mn/p\to1$. Fill any zero entries with signs. The change in
the normalized trace is $o(1)$ by expanding it as an average of products
on four corners. Use the uniform probability measures, writing $M$ also
for the operator $v\mapsto(\mathbb E_j M_{ij}v_j)_i$, and $M^*$ for
its adjoint. Set
$$
 F(z)=z^2-(z-1/2)_+^2,\qquad f(z)=\sqrt{F(z)} .
$$
For every signed indicator of a proportion $z$ of the rows, including
arbitrary choices of the signs, the squared norm of its image under $M^*$
is at most $F(z)+o(1)$ uniformly. The same holds for columns under $M$.

Indeed, in the [finite prefix bound](paley-prefix-operator.md#an-explicit-envelope)
take the source and target sizes $m,n$. The transition point divided
by $m$ tends to $1/2$, since $((p-1)/2+m)/(nm)+2/m\to1/2$. The possible
filled zero changes each signed average by at most $1/m$. Transposing
changes the character by at most a common sign.

## Agreement and disagreement

Put
$$
 g_{ij}=\mathbb E_b M_{ib}M_{jb},\quad q_i=\mathbb E_j g_{ij}^2,\quad
 T=\mathbb E_i q_i,\quad Q=\mathbb E_i q_i^2 .
$$
Thus $T$ is the normalized trace of the filled matrix. For fixed $i,j$
flip row $j$ if necessary so $g=g_{ij}\ge0$. Set $s=q_i+q_j$ and
$c=\mathbb E_k g_{ik}g_{jk}$ in this orientation. The half-sum of the
rows is a signed indicator of proportion $(1+g)/2$. Their half-difference
is one of proportion $(1-g)/2$. Apply the signed bound to the first
and counting to the second. Multiplying by four gives
$$
                s+2c\le1+2g+e,\qquad s-2c\le(1-g)^2 ,
$$
where $e=o(1)$ is nonnegative and uniform.

The average determinant of the three-row correlation matrix, conditional
on $i,j$ and sampling a third row $k$, is $D_{ij}=1-g^2-s+2gc$.
Adding the two bounds above and retaining the disagreement slack gives
$$
       2s\le2+g^2+e,\qquad
       2D_{ij}+2e\ge(1-g^2)(s-1).
$$
For the second inequality let $u=2+g^2+e-2s$. The difference of its
two sides is
$$
 2g((1-g)^2-s+2c)
 +\tfrac12\big((1-g)(3+g)u+(1-g)^2g^2+(1+g)^2e\big).
$$
These are the inequalities in the Lean lemma `pair`. Average the first
over $j$ and the second over $i,j$. With $D=\mathbb E_{i,j}D_{ij}$,
$$
        q_i\le2(1-T)+o(1),\qquad 2D\ge3T-1-2Q-o(1).                   \tag{2}
$$

## Clipping the singular vector

Let $\lambda_j$ be the squared singular values of the averaging operator,
with maximum $r$. The filled sign matrix has
$$
 \sum_j\lambda_j=1,\qquad T=\sum_j\lambda_j^2,\qquad
 D=1-3T+2\sum_j\lambda_j^3 .
$$
The last identity follows by averaging $g c$, in which the row switches
cancel. Thus with $y=\sqrt{T-r^2}\le1-r$,
$$
             T\le r,\qquad D\le1-3T+2(r^3+y^3).                       \tag{3}
$$

Take a real unit top right singular vector $v$ and $t_i=|(Mv)_i|$.
We have $\mathbb E_i t_i^2=r$ and
$$
         r t_i^2\le q_i\le(1-r)+(2r-1)t_i^2 .                         \tag{4}
$$
Indeed $q_i$ is the quadratic form of $M^*M$ on the unit row $M_i$.
Its top component has squared length $t_i^2$ and the other eigenvalues
are at most $1-r$.

Pass to a subsequence on which the bounded scalars converge and the
decreasing rearrangements of the $t_i$ converge almost everywhere to
$t^*$, using compactness of bounded monotone functions. Write the same
letters for limits. The signed indicator bound on row prefixes and
Cauchy–Schwarz give $\int_0^z t^*\le f(z)$ for all $0\le z\le1$.
An endpoint between adjacent fractions changes the integral by $O(1/m)$.

Use the fixed breakpoint and cap
$$
 z_0=333/500,\qquad C=(z_0-1/4)/z_0^2 .
$$
The prefixes of $\min(t^*,\sqrt C)$ are bounded by
$\min(\sqrt C\,z,f(z))$. This last function is concave with decreasing
derivative
$$
 l(z)=\begin{cases}
     \sqrt C & z<z_0,\\
     1/(2\sqrt{z-1/4}) & z>z_0 .
 \end{cases}
$$
Consequently the integral of any increasing convex function of the
clipped values is at most its integral on $l$. To see this for
$(x-u)_+$, maximize the prefix integral minus $uz$ over $z$.
Piecewise linear approximation gives the general continuous case.

The two integrals we use are
$$
\begin{aligned}
 K_2&=\int_0^1 l^2=Cz_0+\tfrac14\log\frac{3/4}{z_0-1/4}<0.772,\\
 K_4&=\int_0^1 l^4=C^2 z_0+\tfrac1{16}
          \left(\frac1{z_0-1/4}-\frac43\right)<0.653 .
\end{aligned}
$$
The [rational verifier](../../../scripts/probes/probe_paley_agreement_trace.py)
bounds the logarithm by the first five terms of $2\operatorname{atanh}$
at the corresponding rational argument plus a geometric remainder.
It also checks the agreement and determinant identities on $1364$
three-row sign tables through five columns up to column flips.

## Retaining the first moment in the fourth-moment estimate

Suppose $T\ge0.638$. Then $r>0.762$ by $T\le r^2+(1-r)^2$ and $r\ge T$.
If $r\ge0.772$, (2) and (4) imply $(t^*)^2\le0.724/r<C$ almost
everywhere, so $r\le K_2<0.772$, impossible. This cap comparison is
checked in `clip`.

Put $a=1-r,\ b=2r-1,\ c_0=a+b/3$. By (2) and (4) we may use the
upper envelope $w_i=a+b\min(t_i^2,C)$ for $q_i$ up to a uniform
$o(1)$, since $a+bC>0.724$. The elementary bound in `truncate` gives
$$
              q_i^2\le c_0 q_i+\max(0,w_i(w_i-c_0))+o(1).
$$
The second term as a function of the clipped $t_i$ is increasing and
convex. Indeed it is zero until $a+b t_i^2=c_0$ and afterwards is
the composition of two increasing convex functions on the relevant
ranges. On the comparison profile $l$ we have $l^2\ge1/3$ everywhere
away from the breakpoint. Hence
$$
\begin{aligned}
 Q&\le c_0T+b\big(a(K_2-1/3)+b(K_4-K_2/3)\big)\\
  &\le \frac{2-r}3 T+\frac{(2r-1)(129+1058r)}{3000}.                 \tag{5}
\end{aligned}
$$
The coefficient of $K_2$ is nonnegative since $r<0.772$. Using the
actual first moment $T$ avoids replacing $q_i$ by its envelope in
both factors.

The Lean lemma `trace_lt` checks that (2), (3), (5), $r\le0.772$
and $y^2=T-r^2$ with $0\le y\le1-r$ imply $T<0.638$. For the numerical
separation, (3) gives $D<0.024$ in the putative range while (2) and
(5) force $D>0.024$. This contradiction proves (1) for $mn/p\to1$.

For the general range, take uniform subsets on the two sides of sizes
$m'=\lfloor m\sqrt{p/(mn)}\rfloor$ and
$n'=\lfloor n\sqrt{p/(mn)}\rfloor$ when $mn>p$. Both tend to infinity
since $m,n\le p$, and $m'n'/p\to1$. For $mn\le p$ retain the original
sizes. Subsampling columns cannot decrease the expected normalized
trace, since it is an average of squared empirical row correlations,
each empirical correlation being unbiased. The transpose gives the
same assertion for subsampling rows. Choosing a restriction with at
least the original trace proves the general bound.

## Limitation

This estimate improves a constant near area $p$. It gives no power
saving at the smaller polynomial sizes needed for the conjecture. In
particular, when $mn\le(p-1)/2$, the [prefix inequalities](paley-prefix-operator.md#failed-extension-to-all-polynomial-sizes)
allow every sign matrix on the rectangle and all restrictions,
including both parts of every row agreement test.
