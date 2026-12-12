# A Paley operator bound on projective points of bounded rational height

For an odd prime $p$, let $\mathcal R_U$ be the subset of $\mathbb P^1(\mathbb F_p)$ represented by coprime integer pairs $(a,b)$ with $\max(|a|,|b|)\le U$. A site is included once even if it has several such representatives. Choose any homogeneous lifts and put $P_{xy}=\chi(\det(x,y))$, where $\chi$ is the quadratic character extended by zero. For integers $1\le R,H\le\lceil\sqrt p\rceil$ and every $\xi>0$,
$$
 \boxed{\displaystyle
       \|P_{\mathcal R_R,\mathcal R_H}\|_{2\to2}
       \ll_\xi p^\xi RH\,(R^{-1/2}+H^{-1/2}).}                         \tag{1}
$$
The same estimate holds after a common projectivity. Changing lifts and applying the projectivity multiply rows and columns by signs and introduce at most one global sign. In particular, (1) applies to the ordinary affine Paley matrix on finite points.

For $R=H$ this gives $O_\xi(p^\xi H^{3/2})$ at **every** odd prime. The set has size $\asymp H^2$ in this range. For a lower bound use the fractions $1\le a\le b\le\min(H,\lfloor\sqrt p\rfloor)$ with $(a,b)=1$. Their pairwise determinants have absolute value below $p$ and at least a constant fraction of the integer pairs are coprime, by the union bound over common divisors. Thus if $H\ge p^\epsilon$ the relative discrepancy saves a power for arbitrary bounded vertex weights on dense subsets. More generally the absolute discrepancy of any subsets of sizes $s,t$ is at most the right side of (1) times $\sqrt{st}$, also for arbitrary complex vertex weights of modulus at most one. In the balanced case this gives a power saving whenever $\sqrt{st}\ge H^{3/2}p^\delta$ with fixed $\delta>0$. The choice of sites and weights can depend on $p$.

The fourth trace proof also shows that on every dense subset of $\mathcal R_H$ the proportion of singular ternary four-site minors is $1/4+O_\xi(p^\xi/H^2)$, by the exact four-site identity. For a subset of size $s\ge4$ the error is $O_\xi(s^{-1}+p^\xi H^6/s^4)$. The restriction to rational height is essential to this proof. The general conjecture allows any set of size $p^\epsilon$ regardless of its height in every common chart. [Four-site identity and discrepancy criterion](paley-four-site-rank.md)

## Why use two determinants?

A single row against a rational triangle has a useful congruence and a size constraint. Arbitrary column weights interfere with that separation. Passing to the Gram matrix removes those weights, while giving two simultaneous determinants. For a fixed pair of rows this leaves a potentially large correlation at a prescribed multiplier modulo the determinant of the rows. The fourth trace sums over *all* pairs of rows. A count of short bases of a two-dimensional lattice allows a mean square over the multiplier, precisely the quantity for which multiplicative Parseval applies.

The analytic input is the externally formalized zero-free half-plane for Dirichlet $L$-functions. This note is a written proof. In particular the Mellin argument and the lattice multiplicity estimate below have not been checked by the Lean kernel here. The referenced verification states the all-modulus theorem for every Dirichlet character, including imprimitive ones. [Statement 3 and independent checks](https://math.mit.edu/~drew/grh/) · [Community Lean formalization](https://github.com/leanprover-community/riemann-hypothesis) · [Growth bound and localized Mellin deduction](paley-short-twisted-intervals.md#analytic-input-and-verification-scope)

We write $p^{o(1)}$ for a factor bounded by $C_\xi p^\xi$ for every fixed $\xi>0$, uniformly in the finite parameters. For $D\le 2R^2$, $p\nmid D$, any Dirichlet character $\psi$ modulo a divisor of $D$, $1\le Y\le 4RH$ and $u\in\mathbb R$, the input gives
$$
    \left|\sum_{1\le j\le Y}\chi(j)\psi(j)j^{iu}\right|
               \ll_\xi p^\xi (2+|u|)^\xi\sqrt{Y}.                         \tag{2}
$$
Indeed $\chi\psi$ is nonprincipal by the Chinese remainder theorem. Apply the localized Mellin estimate in the linked proof with zero additive frequency and replace $L(z,\chi\psi)$ by $L(z-iu,\chi\psi)$. On the shifted line one may factor out $(2+|u|)^\nu$ by $2+|t-u|\le(2+|t|)(2+|u|)$. The modulus is at most $2pR^2\le p^3$ for sufficiently large $p$. Finitely many smaller $p$ are absorbed by the constants.

## A mean square for the multiplier

Fix $D\ge1$ as in (2), $Y=4RH$, and real $u,v$. For a unit $\kappa$ modulo $D$ set
$$
 C_{D,\kappa}(u,v)
     =\sum_{\substack{1\le m,n\le Y\\n\equiv\kappa m\bmod D}}
               \chi(mn)m^{iu}n^{iv}.
$$
Then for every $\xi>0$,
$$
     \sum_{\kappa\in(\mathbb Z/D\mathbb Z)^\times}
        |C_{D,\kappa}(u,v)|^2
       \ll_\xi p^\xi(2+|u|+|v|)^\xi Y^2 .                             \tag{3}
$$
For each term $g=(m,D)=(n,D)$ divides $D$. Put $s=D/g$, $m=gj$, $n=gk$. The congruence becomes $k\equiv\kappa j\bmod s$ on the units. Terms with $g>Y$ are empty. Apart from a unit scalar the contribution of this stratum is
$$
 \frac1{\varphi(s)}\sum_{\psi\bmod s}\overline{\psi(\kappa)}
           \left(\sum_{j\le Y/g}\chi(j)\overline{\psi(j)}\,j^{iu}\right)
           \left(\sum_{k\le Y/g}\chi(k)\psi(k)\,k^{iv}\right).
$$
This formula enforces the unit conditions by extension by zero. The reduction of units modulo $D$ to units modulo $s$ is surjective with equal fiber sizes. Parseval over $\kappa$ therefore gives the sum of squared absolute values of the two-factor products multiplied by $\varphi(D)/\varphi(s)^2$. By (2), decreasing its exponent as needed, this is at most
$$
     O_\xi\!\left(p^\xi(2+|u|+|v|)^\xi
        \frac{\varphi(D)}{\varphi(s)}(Y/g)^2\right).
$$
The totient ratio is at most $g$. Summing the $L^2$ norms over $g$ loses at most $\sum_{g|D}g^{-1/2}\le\tau(D)=p^{o(1)}$ by the elementary divisor bound, proving (3). The convention at $s=1$ is the one-element unit group.

## How many row pairs have a given multiplier?

Represent each row by one primitive integer pair $x=(a,b)$. For two distinct rows $x$ and $y=(e,f)$, set
$$
   \Delta=af-be,\qquad D=|\Delta|,\qquad
   A=\begin{pmatrix}-b&a\\-f&e\end{pmatrix}.
$$
Here $1\le D\le2R^2$ and $p\nmid D$ by distinctness of the projective sites. The image of $\mathbb Z^2$ under $A$ is precisely
$$
        \Lambda_{D,\kappa}=\{(m,n)\in\mathbb Z^2:n\equiv\kappa m\bmod D\}
$$
for a unique unit $\kappa\bmod D$. The first row of $A$ is primitive, so a unimodular change of the input basis makes it $(1,0)$. The second row then has the form $(k,\pm D)$ with $(k,D)=1$ by its own primitivity. Take $\kappa=k\bmod D$.

For fixed $D,\kappa$ there are $O(R^2/D)$ possible ordered pairs of rows. Indeed the two columns of $A$ form an ordered basis of $\Lambda_{D,\kappa}$ of Euclidean lengths at most $\sqrt2 R$, and determine the rows. For a first basis vector $w$ of length in $(S/2,S]$, other such first vectors have distinct directions, since each is primitive in this lattice. Nonparallel directions have angular separation at least $D/S^2$ by the determinant lower bound, and opposite directions have separation $\pi$. Thus there are $O(1+S^2/D)$ choices. For either determinant sign the second vector varies by integer multiples of $w$, giving $O(R/S)$ choices, since $S\le\sqrt2 R$. The first vector must have length at least $D/(\sqrt2 R)$. Summing $O(R/S+RS/D)$ over dyadic $S$ from $\sqrt2 R$ down to this last scale gives $O(R^2/D)$. This bound includes small determinants without any generic position assumption.

## A common majorant for the varying smooth weights

Choose $W\in C_c^\infty(\mathbb R^2)$ nonnegative, at least one on $[-1,1]^2$, and supported in $[-2,2]^2$. Form the matrix
$$
     G_{xy}=\sum_{(c,d)\in\mathbb Z^2} W(c/H,d/H)
                \chi(ad-bc)\chi(ed-fc).
$$
It is positive semidefinite. With the chosen integer representatives $P P^*\preceq G$, because the column square contains a representative of every column site, and the difference is a nonnegative sum of outer products. Thus
$$
      \|P\|^4\le\operatorname{tr}((PP^*)^2)\le\operatorname{tr}(G^2).
$$
The last inequality follows from monotonicity of individual ordered eigenvalues in the positive semidefinite order. The same domination works after restricting the characters to any row or column subset.

For distinct rows change variables $(m,n)=A(c,d)$. Terms with either coordinate zero vanish. We have $|m|,|n|\le Y$. In each of four sign quadrants, fix $\sigma,\tau\in\{\pm1\}$ and define
$$
  F_A(x,y)=J(x)J(y) W\!\left(H^{-1}A^{-1}(\sigma e^x,\tau e^y)^t\right)
$$
with a smooth $J$ equal to one on $[0,\log Y]$, supported in $[-1,\log Y+1]$, with all derivatives bounded independently of $Y$. For the transform with kernel $\exp(-i(ux+vy))$ there is a common majorant
$$
  |\widehat F_A(u,v)|\le B_p(u,v)
    = C\log^2(2p)(1+|u+v|)^{-3}
          \min\{1,|u|^{-1},p|u|^{-2}\}.                              \tag{4}
$$
Use value one for the minimum at $u=0$.

To prove (4), let $\mathcal E=\partial_x+\partial_y$. Acting on the $W$ factor it becomes the physical Euler derivative $z\cdot\nabla_z$ at $z=H^{-1}A^{-1}(\sigma e^x,\tau e^y)^t$. Thus $\mathcal E^jF_A$ for $0\le j\le3$ is a sum of terms with derivatives of $J$ times fixed compactly supported smooth functions $\Psi(z)$. Their $L^1$ norms are $O(\log^2(2p))$. At fixed $y$, $z=z_0+e^x z_1$ traverses a straight line in a single direction. Therefore
$$
        \int_{\mathbb R}|\partial_x\Psi(z_0+e^x z_1)|\,dx\ll 1,
$$
by the bounded length of the intersection of a line with the support box and the gradient bound. A second $x$ derivative adds the same first derivative and a Hessian term bounded by a constant times $|e^x z_1|^2$ on that box. On the support of the log cutoff, $|e^x z_1|\ll YR/(DH)\ll p$. Using one power of $|e^x z_1|$ for the line length shows that the second derivative costs $O(p)$ in the integral. The log cutoffs themselves satisfy the required derivative bounds. Integrating by parts first in $\mathcal E$ and then in $\partial_x$, or using either one alone, proves (4). The $1/|u|$ range is important, since using only second derivatives could introduce a power of $p$.

In particular $\iint B_p\ll \log^3(2p)$, and for $0<\nu<1/2$,
$$
     \iint B_p(u,v)(2+|u|+|v|)^\nu\,du\,dv
            \ll_\nu p^\nu\log^3(2p).                                 \tag{5}
$$
Use coordinates $u,u+v$ and split $|u|$ at $1,p$. This estimate is uniform in the shape of the inverse image of the support box.

## Fourth trace and size of the saving

Fourier inversion of $F_A$ expresses each quadrant contribution to $G_{xy}$, up to a unit sign and the inversion constant, as
$$
    \iint\widehat F_A(u,v) C_{D,\sigma\tau\kappa}(u,v)\,du\,dv .
$$
Cauchy–Schwarz bounds its squared absolute value by a constant times
$(\iint B_p)\iint B_p |C_{D,\sigma\tau\kappa}|^2$. The common majorant permits us to sum over all row pairs inside the integral. Multiplication by $\sigma\tau$ permutes the units, and the four quadrants cost only a constant. For each $D$ apply the row multiplicity bound and (3), then use (5) with arbitrarily small exponents. Consequently
$$
  \sum_{x\ne y}|G_{xy}|^2
    \ll p^{o(1)} Y^2
            \sum_{1\le D\le2R^2}\frac{R^2}{D}
    \ll p^{o(1)} R^4H^2 .
$$
Every diagonal entry is $O(H^2)$ by the support of $W$, giving
$$
          \operatorname{tr}(G^2)\ll p^{o(1)}(R^2H^4+R^4H^2).
$$
Taking fourth roots proves (1). For principal subsets of the height-$H$ set the same fourth trace bound applies by compression. If $N_4$ denotes the count of singular principal four-site minors on such a subset of size $s$, the exact identity
$$
 \operatorname{tr}((P P^*)^2)=s(s-1)(2s-3)+
                8\chi(-1)\left(4N_4-\binom s4\right)
$$
on the subset yields the stated density bound. At $H$ comparable to $\sqrt p$ the complete Paley operator norm $\sqrt p$ can give a better operator estimate. The point of (1) is the power saving at polynomial heights arbitrarily far below $\sqrt p$.

## Relative projectivities and unequal side lengths

Let $\mathcal B(U,V)$ be the analogous projective set with $|a|\le U$, $|b|\le V$. Take $U,V,C,E$ between $1$ and $\lceil\sqrt p\rceil$, and let $T=(t_{ij})$ be an integral matrix with entries of absolute value at most $p$ and $p\nmid\det T$. Set
$$
  L=\max\{U(|t_{21}|C+|t_{22}|E),\,V(|t_{11}|C+|t_{12}|E)\},
           \qquad M=\max(U,V).
$$
Then
$$
  \|P_{\mathcal B(U,V),\,T\mathcal B(C,E)}\|
       \ll p^{o(1)}
          \left((UV)^{1/4}(CE)^{1/2}+\sqrt{M L}\right).                 \tag{6}
$$
For $T=I$ and the same box on both sides, the operator divided by $UV$ is $O(p^{o(1)}\min(U,V)^{-1/2})$. Each side has $\asymp UV$ sites by the coprime pair count, shrinking the positive rectangle by an absolute factor if needed for injectivity. For square boxes with respective side bounds $R,H$ and $K=\max_{ij}|t_{ij}|$, the bound divided by $RH$ is $O(p^{o(1)}(R^{-1/2}+\sqrt{K/H}))$. Thus if $R,H\ge p^\epsilon$ one can independently transform the second set by any such matrix of size $K\le H^{1-\eta}$ for fixed $\eta>0$. For example $T=\left(\begin{smallmatrix}v&u\\0&v\end{smallmatrix}\right)$ gives a relative translation by $u/v$, with the denominator allowed to grow.

To prove (6), smooth the integer column variables before applying $T$, using $W(c/C,d/E)$. The total diagonal contribution to the fourth trace is $O(UV(CE)^2)$. The original row lattice still has index $D$, multiplier $\kappa$, and multiplicity $O(M^2/D)$ by the square-box bound. Now the two determinants are the coordinates of $AT(c,d)^t$ and their magnitudes are $\le Y=4L$. The matrix $AT$ may have nonprimitive rows. Divide its rows by their positive contents $h_1,h_2$. Each divides $|\det T|$, since multiplication by the adjugate of $T$ recovers the original primitive rows times $\det T$. The resulting primitive-row matrix has lattice index
$$
                     D'=D|\det T|/(h_1h_2)
$$
prime to $p$, and a unit multiplier $\kappa'\bmod D'$. For fixed $D,h_1,h_2,\kappa'$, there are at most $h_1$ possible original multipliers $\kappa$. In fact the vector $(1,\kappa')$ belongs to the new lattice, hence $(h_1,h_2\kappa')$ belongs to $AT\mathbb Z^2\subseteq A\mathbb Z^2$, giving $h_1\kappa\equiv h_2\kappa'\pmod D$. This has at most $(h_1,D)$ solutions modulo $D$.

The common smooth majorant argument applies to the reduced determinants, with coordinate limits $Y/h_1,Y/h_2$. The character factors $\chi(h_1 h_2)$ are constant signs. In (3) using these lengths replaces $Y^2$ by $Y^2/(h_1h_2)$, since the two factors in each product in the Parseval formula are bounded separately. This absorbs the extra $h_1$ possibilities above. The sum over the content pairs costs at most $\tau(|\det T|)^2=p^{o(1)}$. All moduli, coordinate sizes, and entries in the inverse linear maps are bounded by fixed powers of $p$. The proof of (2) still works by decreasing the exponent in the growth bound. In (4) the second derivative may cost a larger fixed power $p^c$ in place of $p$. Splitting at $p^c$ in (5) gives $p^{c\nu}$ in place of $p^\nu$, also absorbed by decreasing $\nu$. The non-diagonal sum is therefore $O(p^{o(1)} M^2L^2)$ after summing $D^{-1}$. This proves (6).

For comparison, at equal heights the operator estimate in (1) gives a power improvement over the full norm $\sqrt p$ when $H\le p^{1/3-\eta}$. The fourth trace estimate $O(p^{o(1)}H^6)$ improves the complete-norm trace bound $O(pH^4)$ throughout $H\le p^{1/2-\eta}$, including larger heights where the complete operator norm is preferable.

## Finite checks

The [integer verifier](../../../scripts/probes/probe_paley_rational_height_operator.py) reconstructs Gram entries from the two determinants, checks the multiplier moment by an autocorrelation form of Parseval on every gcd stratum, and compares fourth traces before and after enlarging the column set. Its fixtures include a rectangular box, relative projectivities, and heights rounding up through the square root. Run it from the repository root with Python 3.

~~~sh
python3 -B scripts/probes/probe_paley_rational_height_operator.py
~~~
