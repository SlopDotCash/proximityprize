# Every nonzero paired-ratio shift near the square-root scale

Use the [paired-ratio notation](paley-ratio-rules.md) for disjoint $N$-sets $A,B$ in $𝔽_p$, $p$ prime and odd, $N≤√p$. Define
$$
 M= E_{a≠b∈A}\max_{t∈𝔽_p^×}
 \frac1N\left\|\left(χ(u_{ab}(c)u_{ab}(d)-t)\right)_{c,d∈B}\right\|_{\rm op},
 \qquad u_{ab}(x)=\frac{x-b}{x-a}.
$$
The shift can depend arbitrarily on the ordered anchor pair, with arbitrary bounded vertex weights allowed on the second set by the operator norm.

For a nonzero polynomial $F(X)=α+βX+γX^2$ let $M_F$ be the mean using just $t=F(b)/F(a)$, scoring zero whenever $F(a)F(b)=0$. For every $0<θ<1/10$ there exist $κ,η>0$ such that whenever $p^{1/2-κ}≤N≤√p$, there is a list $\mathcal F$ of at most $N^θ$ such polynomials with
$$
                    M\ll_θ p^{-η}+∑_{F∈\mathcal F} M_F .              \tag{1}
$$
The list depends on the sets. In particular at $N=p^{1/2+o(1)}$, if $M=p^{-o(1)}$ then $\max_F M_F=p^{-o(1)}$, and conversely. The [energy obstruction on a repeated line](paley-ratio-rules.md#the-simultaneous-energy-obstruction-on-a-repeated-line) therefore forces
$$
 E_G(A),E_G(B)≥N^3p^{-o(1)}
$$
in the **same** one-parameter group $G$ attached to a maximizing $F$. These are additive energy, multiplicative energy, or energy in a nonsplit torus after the respective projective changes of coordinates.

This is a reduction of the unrestricted **nonzero** shift problem to a single quadratic ratio. At zero the matrix is always rank one, so these bounds give no cancellation for the original rectangle. The argument uses two inputs, the written [projective surface bound](paley-projective-surfaces.md) and [Bourgain, Proposition 1](https://www.numdam.org/item/10.1016/j.crma.2012.09.011.pdf#page=2).

## Incidences outside rich lines

Write an involution as $T=[U:V:W]$ acting by $x↦(Vx-W)/(Ux-V)$, with $V^2-UW≠0$. Suppose a collection $\mathcal S$ of such points of one determinant square class has size $s≥N^{1-θ/8}$, and every projective line in the parameter plane contains fewer than $N^{1-θ/2}$ points of it. Then
$$
                 ∑_{T∈\mathcal S}|A∩T(A)|\ll_θ N^{1-δ}s             \tag{2}
$$
for some $δ=δ(θ)>0$.

Multiply on the left by a fixed dilation $D$ of matching determinant square class. Choose one determinant-one lift of each $DT$, and take $A'=A∪D(A)$ of size at most $2N$. This only increases the incidence count when replacing $A×A$ by $A'×A'$ and $T$ by $DT$. Bourgain's proposition applies with exponent $θ/8$ and size parameter $r=2$, since $2N<p^{1-θ/8}$ and $2N<s^2$ eventually. It remains to verify that every coset of a proper subgroup of $\mathrm{SL}_2(𝔽_p)$ contains fewer than $s^{1-θ/8}$ selected lifts.

Here is an elementary subgroup check. If $p$ divides the subgroup order, it contains a nontrivial unipotent by Cauchy's theorem. Its powers exhaust a full unipotent root group since the field is prime. If any element moves its fixed point, the subgroup contains two root groups with distinct fixed points. Conjugating these points to zero and infinity gives both elementary triangular groups, generating $\mathrm{SL}_2$ by row reduction. Thus a proper such subgroup fixes a point.

Otherwise take the projective image of order $q$ prime to $p$. If $q>60$, there is a point over the algebraic closure with orbit size at most two. Indeed every nonidentity element has two distinct fixed points. Count nontrivial stabilizers by their orbits, with stabilizer sizes $m_i≥2$:
$$
                   ∑_i (1-1/m_i)=2-2/q.
$$
There are two or three orbits. For two, both $m_i=q$. For three, in increasing order, $m_1=2$ and $m_2≤3$. If $m_2=3$ then $m_3≤5$, forcing $q≤60$. Otherwise $m_3=q/2$.

Consequently the selected lifts in a coset either give at most 60 projective elements, or, upon undoing $D$, send one fixed point to at most two prescribed points. Each source-image condition cuts a line in the involution plane, since it is a linear condition there and the trace-zero matrices applied to a nonzero source vector span dimension two. A line defined over the algebraic closure containing two rational points is rational. Thus the intersection has size at most $60+2N^{1-θ/2}<s^{1-θ/8}$ for large $N$. This proves (2).

## Extracting the list

Take $δ≤1$ from (2). Fix $0<ζ<\min(θ/4,δ/2)$, and choose $ξ,κ>0$ sufficiently small that $β=1/3$ is admissible in the surface estimate and
$$
              p^{1+ξ}/N≤N^{1+ζ},
 \qquad\text{for example if }1+ξ≤(1/2-κ)(2+ζ).
$$
The surface estimate on the trace-zero plane gives at most $N^{1+ζ}$ involutions whose normalized kernel norm on $B,T(B)$ exceeds $p^{-ρ}$ for a fixed $ρ>0$. Call them bad. Repeatedly remove all remaining bad points lying on any line carrying at least $N^{1-θ/2}$ of them. The number of lines used is at most $N^{ζ+θ/2}≤N^θ$.

Every nonzero shift determines a unique involution with $T(a)=b$, namely
$$
               [1-t:b-at:b^2-a^2t] .
$$
Its norm equals the shifted norm by clearing denominators, as in the paired-ratio proof. A pair with maximizing shift giving a remaining bad point costs at most one. Splitting the remaining points into two determinant classes, those of size below $N^{1-θ/8}$ account for at most $2N^{2-θ/8}$ incidences. The others account for $O_θ(N^{2-δ+ζ})$ by (2). Good maxima cost at most $p^{-ρ}$ on average.

On each removed line $αU+βV+γW=0$ the shift satisfies $F(b)=t F(a)$. Unless $a,b$ are both roots this gives the shift in $M_F$. The exceptional ordered pairs cost at most $2N^θ/(N(N-1))$ across all lines. This proves (1), since all remaining errors are smaller than one by a power of $p$.

For the asymptotic consequence apply (1) with each fixed arbitrarily small $θ$. The same maximizing polynomial for a given instance works for every such inequality. The energy assertion follows using (1) of the paired-ratio proof with $m=N-O(1)$, excluding the at most two roots of $F$ as anchors. Quantitatively, for every fixed $0<σ<1$, if in every group at least one of the two energies is at most $N^{3-σ}$, then $M$ saves a power throughout a strip $p^{1/2-κ(σ)}≤N≤√p$. Indeed take $θ=σ/128$, decrease $κ$ until $p≤N^{2+σ/8}$, and use $8k=16$ in the energy bound. Each listed term is then $O(N^{-3σ/128}+N^{-1/2})$, enough to sum the entire list.
