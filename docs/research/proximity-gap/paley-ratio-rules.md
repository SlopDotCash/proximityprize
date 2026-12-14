# Shifting the paired ratio by a rule at each anchor

Let $A,B⊂𝔽_p$ be disjoint $N$-sets for an odd prime $p$, with $p^{1/3+ε}≤N≤√p$, for fixed $0<ε<1/6$. Write $u_{ab}(x)=(x-b)/(x-a)$ and
$$
 D_{ab}(t)=N^{-1}\left\|\left(χ(u_{ab}(c)u_{ab}(d)-t)\right)_{c,d∈B}\right\|_{\rm op}.
$$
This bounds the normalized bilinear discrepancy with arbitrary bounded vertex weights chosen separately for every $a,b,t$. Averages below use ordered distinct anchors $a,b∈A$.

1. Give each $a$ any list $T_a⊂𝔽_p\setminus\{0,1\}$, with $∑_a |T_a|≤N^4/p^{1+ε}$. Then $E_{a≠b}\max_{t∈T_a}D_{ab}(t)≪_ε p^{-η}$ for some $η>0$, with an empty maximum zero. In particular the shift may be chosen after seeing both anchors from a list of $N^3/p^{1+ε}$ choices per row.
2. Give each $a$ an arbitrary nonzero rational function $f_a$ of degree at most $\sqrt{N^3/p^{1+ε}}$. Score poles and zeros as zero. Then $E_{a≠b}D_{ab}(f_a(b))$ has a power saving unless many anchors prescribe **the same quadratic ratio**, in the precise sense below. In particular there is a power saving if, for every nonzero polynomial $F$ of degree at most two, at most $N^3/p^{1+ε}$ anchors have $F(a)≠0$ and $f_a(X)=F(X)/F(a)$ as rational functions.

The shift $0$ is excluded for a reason. At zero the matrix has rank one and norm $N$. Its *unweighted* mean averaged over both anchors is at least the fourth power of the original absolute rectangle bias minus $O(1/N)$ by the box inequality. These results restrict attempts to detect that signal via nearby product shifts. They leave cancellation at zero open.

## The parameter plane

Use coordinates $[U:V:W]$ for the symmetric form $Ucd-V(c+d)+W$. When $V^2-UW≠0$ it gives the projectivity
$$
 T(x)=\frac{Vx-W}{Ux-V},
$$
an involution. Clearing the row and column denominators of the shifted ratio gives
$$
 [U:V:W]=[1-t:b-at:b^2-a^2t],\qquad V^2-UW=t(a-b)^2
$$
for this choice of representative, and $T(a)=b$. The matrix norm is that of the projective determinant kernel on $B,T(B)$ since changing nonzero lifts multiplies rows and columns by signs. Hence the [projective surface bound (1)](paley-projective-surfaces.md) on the trace-zero plane, with $β=1/3$ and $ξ=ε/2$, bounds the number of involutions giving normalized norm at least $p^{-ρ}$ by
$$
 L=p^{1+ξ}/N
$$
for some fixed $ρ>0$. Call these involutions bad. The surface estimate is a written input. Our further counts treat each bad involution as one point, regardless of the number of anchor pairs giving it.

## Lists

When $t≠1$, write $T(x)=h+q/(x-h)$ with $h=V/U$, $q=h^2-W/U≠0$. The derivative at $a$ is $-t$, so $q=t(a-h)^2$. Split $q$ into its two square classes and write $q=e y^2$ with one fixed representative $e$ per class and one choice of $y$ per bad point. For $t$ in that class, $y=±\sqrt{t/e}(a-h)$ describes two lines. They are all distinct in this chart as $a,t$ vary, since slopes are nonzero and the intercept with $y=0$ recovers $a$. A counted incidence determines $b=T(a)$. With $R=∑_a|T_a|$, [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2) therefore bounds the number of bad triples by
$$
 O\big((LR)^{2/3}+L+R+LR/p\big).
$$
For the stated list budget all four terms are smaller than $N^2$ by a power of $p$. The good triples contribute at most $p^{-ρ}$ to the mean maximum.

## Rational rules

Let $d$ be the maximum degree of the rules, taking the larger of numerator and denominator degrees. Over the algebraic closure, the rule at $a$ parametrizes a projective curve $C_a$ in the parameter plane by $b$, using the displayed coordinates with $t=f_a(b)$. It is nonconstant and birational because projection $T↦T(a)$ recovers $b$ generically. The image closure is irreducible and has degree at most $d+2$ by clearing denominators and intersecting with a generic line. Each parameter point gives at most one counted $b$ for this anchor.

A line with equation $αU+βV+γW=0$ contains $C_a$ exactly when
$$
 F(b)-f_a(b)F(a)=0\quad\text{identically},\qquad F(X)=α+βX+γX^2.
$$
This requires $F(a)≠0$. A line arising from the rule is defined over $𝔽_p$ since the parametrization is.

Each nonlinear curve can occur for at most four distinct anchors. To see this, take a single birational parametrization by homogeneous polynomials $U,V,W$ on the projective parameter line of common degree $e$ with no common zero, obtained by homogenizing and canceling. Here $e≥2$ since the curve is not a line. For every anchor $a$ producing this same curve, the projection
$$
                 [aV-W:aU-V]
$$
has degree one after cancellation, since the projection and the fixed parametrization are both birational. Thus its two components have a common divisor of degree $e-1$. For distinct anchors these divisors are coprime, since a common zero would give $U=V=W=0$. Each divides $V^2-UW=U(aV-W)-V(aU-V)$, a nonzero form of degree $2e$. Therefore at most $2e/(e-1)≤4$ anchors qualify.

Remove just the lines prescribed by more than $N^3/p^{1+ε}$ anchors. For all remaining curves their multiplicities $m_C$ sum to at most $N$ and their maximum $M$ is at most $4+N^3/p^{1+ε}$. Put $J=∑_C m_C\#\{\text{bad points on }C\}$. Cauchy over the bad points, splitting equal and distinct curves and using Bézout on distinct curves, gives
$$
 J^2≤L\left(MJ+(d+2)^2N^2\right),\qquad
 J≤LM+(d+2)N√L.
$$
Since each incidence contributes at most one pair per assigned anchor, the mean contribution from all remaining anchors (normalized by all ordered pairs) is
$$
 \ll p^{-ρ}+p^{-ε/2}+(d+2)\sqrt{p^{1+ε/2}/N^3}.
$$
Thus even for $d≤\sqrt{N^3/p^{1+ε}}$ this is $O(p^{-ρ}+p^{-ε/4})$. The list bound above is $O(p^{-ρ}+p^{-ε/3})$ by direct substitution. One can take $ρ=ξ/(200j)$ with $j$ the least power of two at least $\log_2(4/ξ)$ from the cited surface estimate. These are gains on the **shifted** tests only.

## The simultaneous energy obstruction on a repeated line

Fix one of the removed lines $λ$, with $m>N^3/p^{1+ε}$ assigned anchors $A_λ$. We give a further unconditional estimate for
$$
 D_λ=\frac1{m(N-1)}∑_{a∈A_λ,b∈A\setminus\{a\}} D_{ab}(F(b)/F(a))
$$
with the convention about zero shifts. The nonsingular parameter points on $λ$ have the form $Jg$ for $g$ in an abelian group $G$ of projectivities. Indeed take a nonsingular involution $J$ on it and multiply its two-dimensional matrix space on the left by $J^{-1}$. The result is spanned by $I$ and a nonscalar $H$ and is a commutative algebra by Cayley–Hamilton. Its invertible elements modulo scalars form $G$. The only points fixed by a nonidentity element are the rational eigenlines of $H$, at most two points. All other projective points form a regular $G$-orbit: if there are $r$ rational eigenlines, the determinant in the pencil $xI+yH$ vanishes at exactly $r$ rational projective parameters, giving $|G|=p+1-r$. Also $J$ normalizes $G$ since $(Jg)^2=1$ projectively for all $g$, so $J$ preserves the exceptional set as a set.

For $X$ write $X^*$ for its part in the regular orbit and define
$$
 E_G(X)=∑_{g∈G}|X^*∩gX^*|^2≤|X|^3.
$$
This is ordinary group energy in the orbit coordinates. For the constant rule $t=1$, $λ$ gives the reflections $x↦s-x$, $G$ is the translation group and this is additive energy. The other two possibilities for the algebra with distinct eigenlines are the split and nonsplit tori. We claim that for $k=2$,
$$
 D_λ\ll m^{-1}+N^{-1/2}
 +\left(\frac{p E_G(B)}{N^5}\min\left\{1,\sqrt{\frac{E_G(A)}{mN^2}}\right\}\right)^{1/(8k)}.       \tag{1}
$$

Dropping exceptional anchors costs $O(1/m)$ and dropping exceptional rows or columns of the $B$ matrix costs $O(N^{-1/2})$ in normalized norm by Frobenius. Put $r_g=\#\{a∈A_λ^*:Jga∈A^*\}$. These count all eligible pairs up to allowing extra pairs, with $∑_g r_g≤mN$, $r_g≤m$. Expanding the square of this cross-correlation in regular orbit coordinates gives
$$
 ∑_g r_g^2≤\min\{m^2 N,\sqrt{E_G(A_λ)E_G(J^{-1}A)}\}
 ≤\min\{m^2N,m^{3/2}√{E_G(A)}\}.
$$
Indeed the expansion pairs equal group differences, and conjugation by $J$ preserves energy.

For projective labels $z,w$ use any lifts, $P(x,z)=χ(\det[\tilde x,\tilde z])$ and
$$
 K(z,w)=N^{-1}∑_{x∈B^*}P(x,z)P(x,w).
$$
We have $∑_{z,w}K(z,w)^{4k}\ll p$ by the complete Gram estimate in the [surface proof (3)](paley-projective-surfaces.md). Explicitly, expanding gives squared complete character sums over $4k$ sites, bounded by $O_k(p)$ unless all multiplicities are even. The latter tuples contribute $O_k(p^2/N^{2k})$ after normalization, at most $O(p)$ here.

For $Z_g=Jg B^*$ let $d_g$ be the operator norm on $B^*×Z_g$ divided by $N$. Since the largest eigenvalue of $K$ on $Z_g$ is $N d_g^2$, summing squares of its entries gives at least $N^2 d_g^4$. Power means with padding give $∑_{z,w∈Z_g}K(z,w)^{2k}≥N^2 d_g^{4k}$. Put $W(z,w)=∑_g r_g\mathbf1_{z,w∈Z_g}$. Then
$$
 \begin{aligned}
 ∑_{z,w}W(z,w)^2
 &=∑_{g,h}r_g r_h |B^*∩g^{-1}h B^*|^2≤E_G(B)∑_g r_g^2,\\
 \left(N^2∑_g r_g d_g^{4k}\right)^2
 &≤\left(∑_{z,w} K(z,w)^{2k} W(z,w)\right)^2
 \ll p E_G(B)∑_g r_g^2 .
 \end{aligned}
$$
The first inequality is Cauchy at each fixed $g^{-1}h$. Divide the second by $m^2 N^6$ and use Jensen with weights $r_g/(mN)$ padded by zeros. This proves (1).

Consequently a subpower mean score in a sequence of instances requires some repeated line with $D_λ=p^{-o(1)}$, since the line averages enter with total weight at most one. On it $E_G(B)≥N^5 p^{-1-o(1)}$. At $N=p^{1/2+o(1)}$ we can take arbitrarily small fixed $ε$ in the proof, since decreasing $ε$ only relaxes the degree cap. In particular the argument applies to every $d≤p^{1/4-κ}$ for fixed $κ>0$ by taking $ε$ sufficiently small. More precisely choose a line maximizing $m$ among those of score at least half the total mean. For every fixed sufficiently small $ε$ one such line has $m>N^3/p^{1+ε}$ eventually, so the maximizing line has $m=Np^{-o(1)}$. Equation (1) forces both $E_G(A)$ and $E_G(B)$ to be $N^3p^{-o(1)}$ in this same group. The argument gives no cancellation for these simultaneously concentrated configurations.
