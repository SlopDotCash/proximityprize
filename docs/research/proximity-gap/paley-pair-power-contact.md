# Sharp simultaneous contact for arbitrary sums of pair powers

Let $p$ be an odd prime, $d=(p-1)/2$, and $A$ have $4\le m\le d$ distinct field elements. Consider the univariate polynomial
$$
 F(X)=\sum_{\{a,b\}\subset A} c_{ab}(X-a)^d(X-b)^d
$$
over unordered distinct pairs, with arbitrary field coefficients. A matching shift is a point $t\notin A$ where $\chi(t-a)$ is constant over $a\in A$. The following statements address a possible Stepanov argument with all pairs at once.

* The greatest **formal** order at a matching shift among nonzero coefficient arrays is $2\lfloor m/2\rfloor$. Here formal means the first nonzero Taylor coefficient as a rational function of the shift after replacing the leading character products by one.
* At every collection of at least $m-1$ distinct actual matching shifts the maximum of the minimum order is the same. In particular if that many shifts exist, the pair powers are independent.
* At even $m$ the extremizer for formal contact is unique up to scale. It has degree $p-1-m$ and exactly order $m$ at **every** matching shift. At odd $m$ one may use the extremizer on $m-1$ sites.

This is a written obstruction with an [exact probe](../../../scripts/probes/probe_paley_pair_power_contact.py). It leaves actual contact on shorter prescribed lists open. The [Wronskian argument](paley-stepanov-transfer.md#arbitrary-sums-at-fixed-width-and-exponent) controls arbitrary prescribed labels in a sparser parameter range.

## Representing all coefficient arrays

Write $P(X)=\prod_{a\in A}(X-a)$. There is a unique symmetric bivariate polynomial $B$ of separate degrees at most $m-2$ with
$$
             c_{ab}=\frac{B(a,b)}{P'(a)P'(b)}\quad(a\ne b).
$$
Indeed the two spaces have dimension $\binom m2$. A polynomial in the kernel vanishes for fixed $a$ at the other $m-1$ values of the second variable, hence vanishes identically there and then everywhere by interpolation in the first variable.

For a nonzero array factor $B(Y,Z)=(Y-Z)^h R(Y,Z)$ maximally. Then $h$ is even by symmetry in odd characteristic, $R$ is symmetric, and its diagonal $R(X,X)$ is nonzero of degree at most $2(m-2-h)$. Put
$$
 U_{a,l}=\sum_{b\ne a}c_{ab}(a-b)^{-l},\qquad
 D_i=\binom di .
$$
The elementary partial fraction expansion of $S(X)/P(X)$ for $\deg S<m$ is $\sum_b S(b)/(P'(b)(X-b))$. In particular $\sum_b S(b)/P'(b)=0$ when $\deg S\le m-2$. Applying these identities gives
$$
 \begin{aligned}
 U_{a,l}&=0 &&(0\le l<h),\\
 U_{a,h}&=-R(a,a)/P'(a)^2,\\
 U_{a,h+1}&= R_Z(a,a)/P'(a)^2-R(a,a)P''(a)/(2P'(a)^3).
 \end{aligned}                                                       \tag{1}
$$
For the last equality use the constant term at $X=a$ of $R(a,X)/P(X)$.

## First nonzero matching jet

At a matching shift the Taylor coefficient of order $j$ is the value of
$$
 J_j(t)=\sum_{\{a,b\}} c_{ab}\sum_{i=0}^j
                 D_iD_{j-i}(t-a)^{-i}(t-b)^{i-j}.
$$
If $h=0$, $J_1$ has simple pole coefficients $D_1U_{a,0}$. They can all vanish since the diagonal has degree up to $2m-4$. We treat this possibility separately below.

Suppose $h\ge2$. Then $J_0=0$ by (1). For $j\ge1$ the coefficient of $(t-a)^{-s}$ for $1\le s\le j$ is
$$
           C_{s,j-s}U_{a,j-s},\qquad
 C_{s,0}=D_s,\qquad
 C_{s,l}=\sum_{i=0}^{l-1}(-1)^i\binom{l-1}iD_{s+i}D_{l-i}\quad(l\ge1).
$$
This is the binomial expansion about $a$ of the other denominator. For even $h\ge2$ one has
$$
 C_{1,h}=0,\qquad C_{1,h+1}=M_h/4,\qquad C_{2,h}=-M_h/8,\qquad M_h\ne0 .
$$
To verify these scalars use the [moment recurrence](paley-stepanov-transfer.md#a-sum-that-genuinely-gains-orders) with $\alpha=3/2,C=2$. In detail let $E(x^i y^j)=c_i c_j$ with $c_i=(-1)^i D_{i+1}/D_1=(3/2)_i/(2)_i$ in rising factorial notation. Then $M_h=E(y-x)^h$. Substitution gives the first two identities by symmetry and the third using $E[x(y-x)^{h-1}]=-M_h/2$. The recurrence is
$$
                M_0=1,\qquad M_{j+2}=\frac{(j+1)^2}{(j+2)(j+4)}M_j.
$$
All denominators and numerators needed are units since $h\le m-2\le d-2$.

Hence $J_j=0$ through $j=h+1$ by (1), since every positive jet tends to zero at infinity. At the next order only simple and double poles survive. Equation (1) gives their exact partial fractions as
$$
                    J_{h+2}(t)=\frac{M_h}{8}\frac{R(t,t)}{P(t)^2}.    \tag{2}
$$
Indeed the double coefficient is $-M_h U_{a,h}/8$ and the simple coefficient is $M_h U_{a,h+1}/4$, using $R_Y(a,a)=R_Z(a,a)$. Both sides vanish at infinity.

For $h=0$, if $J_1\ne0$ then $J_1$ has at most $m-2$ zeros when $J_0=0$, since its simple pole coefficients sum to $2D_1J_0$. If $J_1=0$ then all $U_{a,0}=0$, including the terms with $R(a,a)$ in (1). The same expansion for $j=2$ has zero double coefficients and simple coefficients $U_{a,1}/4$. Thus (2) still holds with $h=0$ in this case. Its numerator is divisible by $P$, so there are at most $m-4$ zeros outside $A$.

## The next jet forces double zeros

If $h+2<2\lfloor m/2\rfloor$, we also have
$$
                J_{h+3}=\frac{h+3}{2(h+2)} J_{h+2}'                  \tag{3}
$$
provided $J_1=0$ when $h=0$. Indeed $C_{1,h+2}=0$ by symmetry. Put $D=y-x$ and $S=x+y$ just for this calculation. The same [moment identity](paley-stepanov-transfer.md#a-sum-that-genuinely-gains-orders) gives $E(SD^h)=(h+3)M_h/(h+2)$. Thus
$$
 C_{2,h+1}=-E(xD^h)/4=-E(SD^h)/8,\qquad
 C_{3,h}=-E(x^2 D^{h-1})/4=E(SD^h)/8
$$
where the second formula is only needed for $h\ge2$. Comparing the pole coefficients proves (3), since both sides vanish at infinity. When $h=0$ the possible third-order coefficient is zero by $U_{a,0}=0$.

Now suppose the contact exceeds $2\lfloor m/2\rfloor$ on $m-1$ distinct matching shifts. The bound for $J_1$ above first forces $J_1=0$. For $h+2<2\lfloor m/2\rfloor$, equations (2) and (3) force $m-1$ double roots of $R(t,t)$ of degree at most $2(m-2-h)$, impossible. In the maximal case $h+2=2\lfloor m/2\rfloor$, the diagonal degree is at most two, already smaller than $m-1$. This proves both upper bounds. Twisting the array entrywise by $w_a w_b$ proves the same upper bounds on shifts with any prescribed row sign pattern up to global reversal.

## Sharpness

For $m$ even choose $B(Y,Z)=(Y-Z)^{m-2}$. Equation (2) gives exact contact $m$ with no exceptional shifts. Maximal formal contact forces this choice up to scale by the separate degree bounds. To compute the degree of $F$, use the ordered double sum divided by two, with diagonal terms zero. In the expansion at infinity, a coefficient of degree $2d-j$ uses weighted monomials in $a,b$ of total degree $m-2+j$. Such a term vanishes unless both individual degrees are at least $m-1$, since $\sum_a a^i/P'(a)$ is zero below $m-1$ and one there. Thus $j\ge m$. For $j=m$ only bidegree $(m-1,m-1)$ remains. Its coefficient is
$$
 \frac12\sum_{i=0}^{m-2}(-1)^i\binom{m-2}{i}D_{i+1}D_{m-1-i}
             =M_{m-2}/8\ne0 .
$$
For odd $m$ take any $m-1$ sites and extend their extremal array by zero. This finishes the sharpness proof.

For even $m$ the uniform extremizer therefore gives at most $(p-1-m)/m$ matching shifts by degree. This gives no power improvement over the usual perfect-rectangle bound. The result rules out obtaining contact of order asymptotically larger than $m$ by these pair powers uniformly, or simultaneously on $m-1$ or more prescribed matching shifts. It says nothing about certificates with varying exponents or additional polynomial multipliers.
