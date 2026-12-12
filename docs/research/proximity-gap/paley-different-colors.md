# Different-color projections in the quaternary case

For prime $p\equiv3,5\bmod8$, let $s$ be the minimum distance of a linear quaternary quadratic residue code of dimension $(p+1)/2$. Put $W=s+1$. We sharpen the [three-color bound](paley-local-degree.md) to
$$
                        W^2\ge3(p+1)                                      \tag{1}
$$
except at $p=3,5,13$, with $s=2,3,5$ respectively. Equality holds at $p=11$. In particular for Paley graphs with $p\equiv5\bmod8$ and $p>13$ we have $(\delta_{\rm loc}+2)^2\ge3(p+1)$. This is a written proof with [finite checks](../../../scripts/probes/probe_paley_odd_directions.py).

The idea is to use both quadratic classes of slopes. Conjugating one word lets us remove **equal** colors instead of a product color. If the resulting grid is close to the projection bound, differentiation in the slope forces the fiber means to be given by one low-degree rational function. For three large classes this requires all three means to agree in every chart.

## A first-moment refinement

Let $p>3$, $D=(p-1)/2$, and let a set of $n$ points $(u,v)$ occupy $s<p$ first coordinates. In each occupied vertical fiber write $b_u$ for its size and $H_u$ for the sum of its second coordinates. Assume $b_u<p$ and that every value of $u+tv$ has odd multiplicity at every slope in one quadratic class. Put $m=(n-p)/2$ and $h=m+s-1-D$. The [projection lemma](paley-local-degree.md#a-bound-on-the-number-of-full-projections) gives $h\ge0$.

If $m<D$, there are polynomials $L,M$ of degree at most $h$, with $L\ne0$, such that
$$
                     b_u M(u)=H_u L(u)                                   \tag{2}
$$
on every occupied fiber. Hence two distinct means cannot each occur on more than $h$ fibers. Indeed a mean $\mu$ occurring more than $h$ times forces $M-\mu L=0$ identically.

To prove this, use $G(T,X)=\prod(1-(u+Tv)X)^{(p+1)/2}=\sum_i C_i(T) X^i$. As in the projection lemma $C_i=0$ for $m<i<D$. Moreover $C_D$ vanishes on the entire quadratic class and has degree at most $D$, so it is a scalar multiple of $T^D\pm1$. In particular $C_D'(0)=0$.

Let $P(Z)=\prod_u(Z-u)$ over occupied first coordinates and $K=Z^m G(0,1/Z)$. Write $K=R+O(Z^{m-D})$ at infinity, with $R$ its monic polynomial part of degree $m$. Since $2m=n-p$, logarithmic differentiation gives $2K'=K\sum_u b_u/(Z-u)$. Thus
$$
            L=P\left(R\sum_u\frac{b_u}{Z-u}-2R'\right)
$$
has degree at most $s+m-D-1=h$ and $L(u)=b_u P'(u)R(u)$. It cannot vanish identically. Otherwise the residues give $2\operatorname{ord}_uR\equiv b_u\bmod p$ at all occupied points, forcing $2m\ge n$.

Now $\partial_T(Z^mG(T,1/Z))|_{T=0}=-K\sum_u H_u/(2(Z-u))$. By the extra vanishing at $D$ this is a polynomial plus $O(Z^{m-D-1})$. Substituting $R$ for $K$ preserves the error. Thus $R\sum_u H_u/(Z-u)$ minus its polynomial part, multiplied by $P$, is a polynomial $M$ of degree at most $h$ and $M(u)=H_u P'(u)R(u)$. This proves (2).

## Independent anchors

Use an extended minimum word as in the [quaternary construction](paley-local-degree.md). Nonzero symbols have three colors, with counts $a\ge b\ge c$ and sum $W$. The counts have the same parity since the extended sum is zero, and at least two colors occur. The code is stable under moving any occupied point to infinity by $u\mapsto1/(r-u)$, permuting the extended symbols. Take two copies and choose anchors of **different** colors, of counts $a_i,a_j$. Do not rescale. The finite words $f,g$ have sums equal to the respective anchor values $\alpha,\beta$.

Conjugation in $\mathbb F_4$ switches the two nonzero Fourier classes since $2$ is nonsquare modulo $p$. Hence for square $t$ the convolution of $f$ with the $t$-dilate of $\overline g$ is constant, of value $\alpha\overline\beta$ since $p=1$ in the alphabet. This value is neither zero nor one. The binary trace kills $0,1$ and sends both other values to one. A product of two nonzero symbols with the second conjugated is one precisely when the colors coincide. We therefore have odd projections for all square slopes on the different-color grid.

It has $n=(W-1)^2-(a^2+b^2+c^2)+a_i+a_j$ points, because removing the anchor row and column deletes disjoint sets of equal-color pairs. The projection lemma with at most $s=W-1$ occupied first coordinates gives
$$
             L_0=p+1-(ab+bc+ca)\le (a_i+a_j)/2.                          \tag{3}
$$
If each class has size at least two, all $s$ coordinates occur and the slack $h$ in (2) is $(a_i+a_j)/2-L_0$.

## A violation would equate the three means in every chart

Suppose $W^2<3(p+1)$. Then
$$
       V=\frac{(a-b)^2+(b-c)^2+(c-a)^2}{6}<L_0,
$$
since $W^2=3(ab+bc+ca+V)$. If $c=0$, then $W^2/12\le V<L_0\le W/2$, hence $W<6$. The two positive counts must be even, so both are two and (3) implies $p\le5$.

Assume $c>0$ and $p>5$. Let $\Delta=a-c$, which is even. We claim $L_0\ge\Delta/2+2$.

* For $\Delta\ge4$ use $V\ge\Delta^2/4$ and integrality.
* For $\Delta=0$ the only smaller positive possibility is $L_0=1$, giving $p=3c^2$.
* For $\Delta=2$ the parity condition gives $b=a$ or $b=c$ and $V=4/3$. If $L_0=2$ then $p=(3c+5)(c+1)$ or $(3c+1)(c+1)$ respectively.

Fix any right anchor. Choose a left anchor in a smallest class of different color, giving $a_i+a_j\le a+c$. By (3),
$$
             0\le(a_i+a_j)/2-L_0\le c-2.
$$
Thus $c\ge2$, so this quantity really is $h$, and $m<D$ since $h<s-1$. Each left color occurs at least $c-1>h$ times. Its vertical fiber is the union of the other two finite color classes on the right. By (2) these three unions have the same mean. Adding their sums and sizes counts every symbol twice, so the total has this same mean. Subtraction proves that the individual classes have that mean as well. This holds for **every** right anchor.

## Consequences for the three polynomials

Begin in a chart with all occupied points finite, possible since $W\le(p+3)/2<p+1$. Let $A,B,C$ be the monic polynomials of the three color classes of degrees $a,b,c$. Moving a root $r$ of $A$ to infinity gives
$$
       \frac{A''(r)}{2(a-1)A'(r)}
           =\frac{B'(r)}{b B(r)}=\frac{C'(r)}{c C(r)},                 \tag{4}
$$
since the finite positions are reciprocals $1/(r-x)$. The two cyclic versions hold too. Therefore
$$
             \frac{A''B}{a(a-1)}+\frac{AB''}{b(b-1)}
                          -\frac{2A'B'}{ab}=0 .
$$
Indeed the left side has degree at most $a+b-2$ and vanishes at all $a+b$ roots of $AB$.

Write $u=A'/(aA),v=B'/(bB),w=C'/(cC)$. Combining the three identities gives $A''/(a(a-1)A)=uv+uw-vw$ and its cyclic permutations. Consequently $u'=(a-1)(uv+uw-vw)-au^2$, and subtraction gives
$$
       (u-v)'/(u-v)=-au-bv+(a+b-2)w .
$$
The polynomial $T_{AB}=AB(u-v)$ is nonzero by the poles of $u$, has degree at most $a+b-2$ by leading cancellation, and satisfies
$$
                  T_{AB}'/T_{AB}=\frac{a+b-2}{c}\,C'/C .
$$
All roots of $C$ have the same multiplicity $j$ in $T_{AB}$, since its degree is less than $p$ and their multiplicities agree modulo $p$. Now $jc\equiv a+b-2\bmod p$ with $0\le jc\le a+b-2<p$, giving equality. In particular $T_{AB}$ is proportional to $C^j$. Cycling gives
$$
                a\mid b+c-2,\qquad b\mid a+c-2,\qquad c\mid a+b-2.
$$

The first relation forces $a=b+c-2$, because $0<b+c-2<2a$. If $c=2$ then $a=b$ is even and $(b-2)^2/3=V<(b+2)/2$, so $b=2$ or $4$. The former gives $p=13$ by (3) and $L_0\ge2$, while the latter gives $p=34$ by $L_0\ge3$. If $c>2$, the second relation gives $b\mid2c-4$, forcing $b=2c-4$ and $a=3c-6$. Thus $c$ is even. For $c\ge6$ we would have $V\ge(c-3)^2>(3c-4)/2=(b+c)/2$, impossible by (3). This leaves $(6,4,4)$ with $ab+bc+ca=64$ and $3\le L_0\le4$. The only possible prime is $67$.

## The final configuration

For $(6,4,4)$ we have $T_{BC}\propto A$, $T_{CA}\propto B^2$, $T_{AB}\propto C^2$. As $AT_{BC}+BT_{CA}+CT_{AB}=0$, there is a relation
$$
                 \lambda A^2+\mu B^3+\nu C^3=0
$$
with all coefficients nonzero. Homogenize, using degrees $6,4,4$. At the six roots of $A$, $B/C$ takes at most three values. Move two with equal value to $0,\infty$ by a projectivity over $\mathbb F_{67}$. Rescale $B,C$ to have leading coefficient one. They also have equal constant terms, and evaluating at infinity makes the relation $B^3-C^3=\kappa A^2$, $\kappa\ne0$.

Take a primitive cube root $\zeta$ in $\mathbb F_{67}$. The three homogeneous quartics $B-\zeta^i C$ are pairwise coprime because $B,C$ are. Their product is a scalar times the square of a split squarefree form. Thus each is a scalar times the square of a split quadratic with distinct roots. In particular $B-C$ is proportional to $X^2Y^2$. Dehomogenize the other two and divide by $1-\zeta^i$ to obtain $U^2,V^2$ for monic split quadratics. Their difference is a **nonzero** scalar multiple of $X^2$, since the normalized difference is a nonzero multiple of $B-C$. As $U+V$ has degree two, $U-V$ is constant and $U+V=2X^2$. Thus $U=X^2+t$, $V=X^2-t$ with $t\ne0$. Their splitting would make $-1$ square modulo $67$, a contradiction.

This proves (1). The verifier checks the small distances directly and tests 6,002 different-color grids from the sum-one minimum words at $p=3,5,11,13,19$. The projection hypothesis here comes from exact Fourier zeros of codewords. It is unavailable for general signed discrepancies.
