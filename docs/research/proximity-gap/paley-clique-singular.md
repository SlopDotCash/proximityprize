# The singular determinant case in the Riccati argument

Retain the notation of the [Riccati argument](paley-clique-riccati.md) and suppose the degree-ten factor of $\det M$ vanishes modulo $p$. Write $\Phi(n)$ for that irreducible factor. All computations with rational constants in this note take place in $\mathbb Q[n]/(\Phi)$. Equalities there, and nonvanishing assertions there, hold at any root of $\Phi$ modulo all sufficiently large primes by clearing denominators and applying Bézout. This excludes only finitely many constant primes. The [accompanying exact calculation](../../../scripts/probes/probe_paley_clique_singular.py) verifies irreducibility, the substitutions and the nonvanishing tests.

Suppose $r>3s$ and $s>4$. As before $D\ne0$ by the two leading coefficients at a multiple root. Choose an affine chart of full degrees $r,s$ for $R,D$. There are more than $2s$ simple roots of $R$, since each root of order $j\ge2$ costs $2j-2\ge j$ in $D$.

## A third-order equation

Set
$$
 a=1/c_1,\qquad b=-a c_2,\qquad \rho=\eta a/v,\qquad
 Y=R'/R,\quad U=R''/R,\quad\theta=\Delta=D'/D .
$$
Here $a,b$ are constants, unrelated to the local coefficients at a multiple root. The first row of the matrix identity at every simple root gives $B=bR''+a\theta R'$. The singularity condition is
$$
 \eta b+w(r-2)/r=0 .
$$
Thus the second row gives $E=\rho D'$ at every simple root, hence identically by degree. Further,
$$
          B/R=bU+a\theta Y+\mu ,
          \qquad D\mu\in\overline{\mathbb F}_p[X],\quad \deg(D\mu)\le s-2 .
$$
Indeed $DB-bDR''-aD'R'$ is divisible by $R$ at its simple roots, and at roots of order $j\ge2$ its order is at least $3j-4\ge j$. The last assertion uses the degree caps in the full-degree chart. In particular $\mu$ has poles only at $D=0$. Their orders are at most two by the displayed expression for $B/R$, since $Y$ has only simple poles, $U$ at most double poles, and at multiple roots of $R$ the order of $B$ is at least $j-2$.

Put $g=b-u,\ \ell=C+b$. Both $g$ and $b-w$ are nonzero. Then
$$
 F=PD/R^2=gU+a\theta Y+\mu+vY^2 .
$$
In the identity for $PE/R^2$ use $Y'=U-Y^2$, $B/R=bU+a\theta Y+\mu$ and $E/D=\rho\theta$. The coefficient of $YU$ after writing $U'=R'''/R-YU$ vanishes by singularity, and that of $\theta Y^2$ vanishes by $\eta a=\rho v$. The result is
$$
 \begin{aligned}
 R'''/R&=A\theta U+Z Y+W,\\
 A&=(\rho g-a)/(b-w),\\
 Z&=(-a\theta'+\rho a\theta^2-(1+\eta)\mu)/(b-w),\\
 W&=(-\mu'+\rho\theta\mu)/(b-w).
 \end{aligned}                                                     \tag{S1}
$$

## A quadratic form and its derivative

For formal variables $U,Y$ write $\partial$ for the derivative in $X$ extended by
$$
 \partial U=-YU+A\theta U+Z Y+W,\qquad \partial Y=U-Y^2 .
$$
This is compatible with evaluating at the actual $U,Y$. Put $\mathcal A=\partial+2Y-\theta$ and
$$
 \begin{aligned}
 h&=g+2v,\qquad d=a-v,\qquad e=g(A-1)+a,\\
 H&=gZ+a(\theta'-\theta^2)+2\mu,\qquad I=gW+\mu'-\theta\mu .
 \end{aligned}
$$
Thus $\mathcal A F=hYU+d\theta Y^2+e\theta U+HY+I$. The differential equation for $P$ gives a polynomial vanishing at the actual $U,Y$,
$$
 Q=\mathcal A^2F-K Y\mathcal A F-(\ell U+a\theta Y+\mu)F .
$$
The cubic terms vanish since $Kh+v\ell=Kd+av=0$. More explicitly,
$$
 \begin{aligned}
 Q&=q_2U^2+q_{12}\theta YU+q_{11}Y^2+q_{02}U+q_{01}Y+q_{00},\\
 q_2&=h-\ell g\ne0,\qquad q_{12}=h(A-1)+2d+(1-K)e-a(\ell+g),\\
 q_{11}&=hZ+d(\theta'-\theta^2)+(1-K)H-v\mu-a^2\theta^2,\\
 q_{02}&=e(\theta'+(A-1)\theta^2)+H-(\ell+g)\mu,\\
 q_{01}&=hW+e Z\theta+H'-\theta H+(2-K)I-2a\theta\mu,\\
 q_{00}&=eW\theta+I'-\theta I-\mu^2.
 \end{aligned}                                                      \tag{S2}
$$
Put $J=2A+q_{12}/q_2$. Then
$$
             S=\partial Q+(2Y-J\theta)Q
$$
also vanishes at the actual $U,Y$. As a formal polynomial it is quadratic or lower and its $U^2$ coefficient is zero, by the choice of $J$.

## Counting common roots

First count common roots. A root of $D$ that also lies on $R$ must have order $j\ge2$ on $R$, since a simple root would give $PD=v R'^2\ne0$. Put $m=\operatorname{ord}D\ge2j-2$. If $m>2j-2$, both coefficients in (3) of the Riccati argument vanish by $E/D=\rho\theta$, impossible also modulo $\Phi$. If $m=2j-2$ we have
$$
                       e_0-\rho(2j-2)f=0
$$
directly from (1) and (3) of that argument. This is a nonzero constant times $j(j-1)(j-2)$ modulo $\Phi$ by the certificate. Thus every such root is double in both forms. Let $h_0$ count them. The number of simple roots of $R$ is $r-2h_0$ and the number $d_0$ of distinct roots of $D$ is at most $s-h_0$.

## The fourth coefficient in the singular case

Write $L_4=n-1+c_4$ with $c_4=105/(16n(n+1)(n+2)(n+3))$ as in the original jet formulas. This $L_4$ is a unit modulo $\Phi$. Put
$$
\begin{aligned}
 m_*&=K+C+u=-3/L_2,\qquad
 \xi=(-5/L_4-K-3C)/3,\\
 \psi&=-\frac13\left((3K+C+u-3)m_*+
 \frac{10(n-1)m_*}{L_4}+
 \frac{10(\binom{n-1}2-c_4)m_*^2}{3L_4}\right).
\end{aligned}
$$
At a projective root of $P$ center as in the odd-coefficient argument, writing the resulting polynomials without bars. Rescale $P$ and the pair $(R,B)$ so that at zero $P'=R=1$. There $P''=R'=0$, $B=uR''$ and $P'''=m_*R''$. The third derivative of the equation for $RP''$ and the fourth coefficient of the Taylor identity give
$$
\begin{aligned}
 P^{(5)}&=(K+3C)R^{(4)}+3B''+(3K+C+u-3)R''P''',\\
 0&=5R^{(4)}+L_4P^{(5)}+10(n-1)R''P'''
       +\tfrac{10}3(\tbinom{n-1}2-c_4)(P''')^2.
\end{aligned}
$$
Thus $B''=\xi R^{(4)}+\psi(R'')^2$ there.

Define the constants
$$
 a_*=\frac{2(r-5)}r,\quad b_*=\frac{(r-4)(r-5)}{r(r-1)},\quad
 c_*=\frac{4(r-3)}r,\quad d_*=\frac{3(r-2)(r-3)}{r(r-1)},\quad
 \zeta=\frac{\psi+b_*u-\xi d_*}{u^2}.
$$
Then the expression
$$
 \mathcal W=RB''-a_*R'B'+b_*R''B
       -\xi(RR^{(4)}-c_*R'R'''+d_*(R'')^2)-\zeta B^2
$$
vanishes at every centered root and transforms with weight $2r-8$. To check the transformation, for a form of degree cap $l$ strip the factor $(1+bt)^{l-2j}$ from its transformed derivative of order $j$ under the centering change. The resulting derivative is
$$
   \sum_{i=0}^j\binom ji (l-i)^{\underline{j-i}}
        (b(1+bt))^{j-i} f^{(i)}
$$
at the transformed point, by differentiation. Substitution cancels all terms involving $b(1+bt)$ separately in each derivative expression in $\mathcal W$. Under inversion the same rule applies with $b(1+bt)$ replaced by $-t$ and an additional sign $(-1)^j$, by differentiation of $t^lf(1/t)$. Both derivative orders are even in total. Consequently
$$
                          \mathcal W=P F_4,\qquad \deg F_4\le s-4 .
$$
This follows by divisibility at every root of the squarefree projective form $P$, including infinity in the original chart.

### A quadratic comparison

Divide $\mathcal W=P F_4$ by $R^2$ and use (S1) to obtain the quadratic
$$
 Q_4=\mathcal W/R^2-(F_4/D)F
$$
in $U,Y$ that vanishes at the actual solution. Indeed $R'''/R$ and $B'/R$ are affine linear, with
$$
 \frac{B'}R=(bA+a)\theta U+(bZ+a\theta'+\mu)Y+bW+\mu' .
$$
Applying $\partial+Y$ to an affine linear form in $U,Y$ leaves an affine linear form by (S1), so $B''/R$ and $R^{(4)}/R$ contribute no quadratic terms. Direct substitution gives
$$
\begin{aligned}
 [U^2]Q_4&=b_*b-\xi d_*-\zeta b^2=:\sigma q_2,\\
 [UY]Q_4&=\big(-a_*(bA+a)+b_*a+\xi c_* A-2\zeta ab\big)\theta
                      =\sigma q_{12}\theta,\\
 [Y^2]\big(Q_4-\sigma Q\big)&=
 (-a_*b+\xi c_*)Z-a_*a\theta'-a_*\mu-\zeta a^2\theta^2-\sigma q_{11}-vF_4/D\\
 &=:t_1\theta'+t_2\theta^2+t_3\mu-v F_4/D .
\end{aligned}
$$
Here $\sigma$ is defined by the first line, and the second equality in the second line is a scalar identity modulo $\Phi$. At every simple root of $R$, the variable $Y$ has a simple pole, $U$ has at most a simple pole and all coefficients are regular because $D$ is nonzero there. Hence the last displayed coefficient vanishes at every such root. Multiplication by $D^2$ clears its denominators and yields a polynomial of degree at most $2s-2$, using $\deg F_4\le s-4$ and $\deg(D\mu)\le s-2$. More than $2s$ simple roots imply
$$
               t_1\theta'+t_2\theta^2+t_3\mu-v F_4/D=0.             \tag{S4a}
$$

At a simple root of $D$ the last two terms have poles of order at most one, whereas $t_2-t_1\ne0$ modulo $\Phi$. This excludes simple roots. At a common double root the coefficients at order $-2$ in $\mu$ and $F_4/D$ are respectively
$$
           \mu_2=-2(C+b)-4a,\qquad
           G_2=\frac{4(-b_* C-\xi d_*-\zeta C^2)}{-2C-u(2-4\tau)}.
$$
For the latter equality, use $F_4/D=(\mathcal W/R^2)/(PD/R^2)$ and $B/R\sim -2C/t^2$, $R''/R\sim 2/t^2$ in the leading coefficients. Here $\sim$ refers only to the principal term. The denominators are nonzero by the certificate. Only the terms $b_*R''B-\xi d_*(R'')^2-\zeta B^2$ can contribute at order $-4$ in $\mathcal W/R^2$. Now $-2t_1+4t_2+t_3\mu_2-vG_2\ne0$ modulo $\Phi$, contrary to (S4a). Thus **$R$ is squarefree, $D$ is disjoint from $R$ and $d_0\le s/2$**.

### Two more tests at each root of $D$

Keep the formulas
$$
 \begin{aligned}
 A_1=[YU]S&=2q_2 Z+q_{12}(\theta'+(A-J)\theta^2)+2q_{11}+q_{02},\\
 C_1=[Y^2]S&=q_{12}\theta Z+q_{11}'+q_{01}-J\theta q_{11}.
 \end{aligned}
$$
By (S4a), $Q_4-\sigma Q=T_2U+T_1Y+T_0$. Put $\gamma=(b-\xi)A+a$ and $f_4=F_4/D$. Expansion gives
$$
 \begin{aligned}
 T_2&=\gamma(\theta'+A\theta^2)+(b-\xi)Z+a\theta'
       +(1+b_*-2\zeta b)\mu-gf_4-\sigma q_{02},\\
 T_1&=\gamma\theta Z+(b-\xi)Z'+a\theta''+\mu'
        +(1-a_*)(bW+\mu')+\xi(c_*-1)W-2\zeta a\theta\mu
        -a\theta f_4-\sigma q_{01}.
 \end{aligned}
$$
At a simple root of $R$ let $z$ be the value of $U/Y=R''/R'$. Divide $Q,S$ by $Y^2$ and $Q_4-\sigma Q$ by $Y$ there. We obtain
$$
 q_2z^2+q_{12}\theta z+q_{11}=0,\quad A_1z+C_1=0,\quad T_2z+T_1=0.
$$
In particular the two functions
$$
        L=q_2C_1^2-q_{12}\theta A_1C_1+q_{11}A_1^2,\qquad
        L_*=A_1 T_1-C_1 T_2
$$
vanish at every one of the $r$ roots of $R$, even if a linear coefficient vanishes. Both are regular at infinity. All finite poles lie at roots of $D$. The pole orders of $A_1,T_2,q_{11},f_4$ are at most two, using (S4a) for $f_4$. For $C_1,T_1$ they are at most three. Thus $L,L_*$ have poles of order at most six and five, respectively. Since $r>3s\ge6d_0$, both functions vanish identically.

Consider any root of $D$ of order $m$ and put its local coordinate equal to $t$. Then $\theta=m/t+O(1)$, and $\mu=B/R-bU-a\theta Y$ has at most a simple pole since $R\ne0$ there. Introduce the polynomials
$$
 \begin{aligned}
  Z_e&=[t^{-2}]Z/m,\qquad f_e=[t^{-2}]f_4/m=(-t_1+mt_2)/v,\\
  Q_e&=[t^{-2}]q_{11}/m,\qquad B_e=[t^{-2}]q_{02}/m,\qquad
  C_e=[t^{-3}]q_{01}/m .
 \end{aligned}
$$
These are obtained by retaining just the top pole orders in the displayed expressions. For instance $Z_e=(a+\rho a m)/(b-w)$. The first four have degree at most one in $m$ and $C_e$ has degree at most two. The corresponding normalized leading coefficients of $A_1,C_1,T_2,T_1$ are
$$
 \begin{aligned}
  a_e&=2q_2 Z_e+q_{12}(-1+(A-J)m)+2Q_e+B_e,\\
  c_e&=q_{12}m Z_e-(2+Jm)Q_e+C_e,\\
  u_e&=\gamma(Am-1)+(b-\xi)Z_e-a-g f_e-\sigma B_e,\\
  v_e&=\gamma m Z_e-2(b-\xi)Z_e+2a-a m f_e-\sigma C_e .
 \end{aligned}
$$
In particular $[t^{-6}]L/m^2$ and $[t^{-5}]L_*/m^2$ are given by
$$
       q_2 c_e^2-q_{12}m a_e c_e+m Q_e a_e^2,\qquad
       a_e v_e-c_e u_e .
$$
Their degrees are four and three. The exact calculation interpolates them at $m=0,1,2,3,4$ over $\mathbb Q[n]/(\Phi)$ from their polynomial expressions, then verifies by Euclidean division that they are coprime. Thus they cannot have a common root modulo any sufficiently large prime satisfying $\Phi(n)=0$. But $m$ is such a root because $L=L_*=0$, and $0<m\le s<p$. This contradiction finishes the singular case.

~~~sh
uv run --no-project --with sympy python scripts/probes/probe_paley_clique_singular.py
~~~
