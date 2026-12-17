# Sharp list estimates at a growing number of extra agreements

Take $n\mid p-1$ for a prime $p$ and $k/n\in\{1/2,1/4,1/8,1/16\}$.
Evaluate on any multiplicative coset of size $n$. At every positive
interleaving width let $L(t)$ be the maximum list at $t$ or more
joint agreements. Put
$$
       h=k+d,\qquad Z_d=\frac{\binom nh}{n p^{d-1}},\qquad d\ge2 .
$$
For every fixed $d$, uniformly over widths and the four rates,
$$
 \begin{array}{ll}
 p\le n^{2d/(2d-1)} &\Longrightarrow L(k+d)=\Theta_d(Z_d),\\[2mm]
 n=o(p),\quad p^{d-1/2}=o(n^d)
        &\Longrightarrow L(k+d)=(1+o(1))Z_d .
 \end{array}                                                     \tag{1}
$$
The [sharper column argument](general-extra-agreements-sharp.md) removes
the restriction $n=o(p)$ in the second line and the first condition in (2).
There is no divisibility condition besides $n\mid p-1$. The second
conclusion also holds for growing $d$ when
$$
       d\log(2d)=o(\log(p/n)),\qquad
       d\log(2d)=o\left(\log\frac{n^d}{p^{d-1/2}}\right),
                                                                    \tag{2}
$$
where the latter logarithm is required to be positive. For example
one may take $p/n$ between $n^{1/(6d)}$ and $n^{1/(3d)}$ and
$d^2\log(2d)=o(\log n)$ whenever such primes and lengths occur.
These are written asymptotic assertions subject to the stated size
conditions. They do not settle the numerical sponsor regime.

The lower bound $L(k+d)\ge\lceil Z_d\rceil$ holds whenever $h\le n$.
Normalize the coset to $G=\mu_n$. Group monic locators
$L_A=\prod_{u\in A}(X-u)$ of $h$-subsets by their constant
coefficient and the next $d-1$ coefficients after the monic one.
There are at most $np^{d-1}$ classes. In a largest class let $H$
consist of these terms and the monic term. The messages $(H-L_A)/X$
have degree below $k$ and agree with $H/X$ on the respective sets.
Repeat the row at any width.

For the upper bound we keep exactly $d+1$ errors with $k+d$ hits.
The local equations form a pencil. A simple fibre over the value
at zero ensures independent extraction of subgroup roots on an
ordered splitting curve. When too many pencils lack that fibre,
an interpolation argument puts almost the entire received word
on one rational function. We then recover the leading constant
by counting locator residues with Hayes characters.

Throughout the proof take $d\log(2d)=o(\log n)$ and
$p\le n^{2d/(2d-1)}$, as follows in either regime. All constants
in $\exp(O(d\log(2d)))$ are absolute.

## 1. The pencil in a column

Pack all received rows as coordinates in a basis of a finite
extension of $\mathbb F_p$. Equality in that field is joint equality.
Work in its algebraic closure $K$. Write $y$ for the received word.
By interpolation on $k$ hits, the number of messages with more than
$h$ hits is at most
$$
       \binom nk/\binom{h+1}k
        \le \binom nh \exp(O(d\log(2d))) n^{-d-1}.            \tag{3}
$$
Here $k/n$ is bounded away from zero and $h\le n/2+o(n)$.

For a remaining message $f$ take its exact hit set $A$ of size
$h$, and put $m=d+1$. Choose an ordered $m$-tuple of distinct errors
with underlying set $S$, forming a column $U=A\cup S$. The tuple
determines the message in this column. Set
$$
          g(u)=L_A(u)/(y(u)-f(u))\ne0
                     \qquad(u\in G\setminus A).
$$
On polynomials of degree at most $2d$ the column functional is
$$
       \Phi(J)=\sum_{u\in U}\frac{y(u)J(u)}{L'_U(u)}
              =\sum_{u\in S}\frac{J(u)}{g(u)L'_S(u)} .
$$
Indeed $\deg(fJ)\le k+2d-1=|U|-2$. For every tuple in the
column its monic locator $L$ satisfies
$\Phi(X^jL)=0$ for $0\le j<d$. Taking one tuple $S$ as reference,
the full space of monic degree-$m$ solutions is
$$
                   L_S+t Q,\qquad Q(u)=g(u)\ (u\in S),
                            \qquad\deg Q\le d .                \tag{4}
$$
Evaluations on $S$ of a difference divided by $g$ lie in the kernel
of the $d$ checks with weights $u^j/L'_S(u)$. That kernel consists
exactly of the constants by Lagrange interpolation and Vandermonde
rank. In particular $L_S,Q$ are coprime.

Call $S$ good when the unique polynomial $B$ of degree at most
$m$ with $B(0)=0$ and $B(u)=g(u)$ on $S$ has degree $m$ and is
squarefree. Equivalently
$$
                 B=Q-\frac{Q(0)}{L_S(0)}L_S
$$
has nonzero leading coefficient and simple roots. In (4) this
means the member vanishing at zero exists and has $m$ distinct
finite roots.

## 2. Counting a good column

Write $r=(p-1)/n$. The number of ordered grid tuples in a column
having a good tuple is
$$
           \le \exp(O(d\log(2d)))\left(p/r^m+\sqrt p\right).
                                                                  \tag{5}
$$
If there is only one unordered tuple, use its $m!$ orderings.
Otherwise choose a good reference and rescale $Q$ to the difference
of two distinct tuple locators. This gives (4) over $\mathbb F_p$.
The simple-fibre condition is unchanged. The rational map
$X\mapsto-L_S(X)/Q(X)$ has degree $m<p$, hence is separable.
The parameter $t_0$ corresponding to $X=0$ has an unramified
fibre of $m$ distinct finite roots including zero.

Over the parameter line remove infinity, $t_0$ and the branch
values, in total $O(m)$ geometric points by Riemann–Hurwitz.
The variety ordering all $m$ roots $x_1,\ldots,x_m$ is finite
étale of degree $m!$ on this open set. Over the algebraic closure
it has at most $m!$ connected components, each of degree at most
$m!$. The function field of each component is a splitting field.
Each coordinate is nonconstant since $t=-L_S(x_i)/Q(x_i)$.
On the complete smooth model every coordinate therefore vanishes
somewhere. Above $t_0$ the ordered cover extends étale since the
specialized roots are distinct. At a place where $x_i=0$, its
order is one by simplicity of the fibre, and every other coordinate
is a unit there.

Adjoin $m$ roots $v_i$ with $v_i^r=x_i$. On each geometric
component the extension has degree exactly $r^m$ and is a field.
At the indicated simple zero of $x_i$, adjoining roots of any
other coordinates is unramified since $p\nmid r$ and they are
units. The equation for $v_i$ is then Eisenstein. This proves the
assertion successively in any order. On the open set the new cover
remains étale since the coordinates are units. All ramification
on the projective completion is tame: the splitting field group
embeds in the symmetric group on $m<p$ letters and the further
tower is a Kummer extension of degree prime to $p$.

There are still at most $m!$ geometric components, each of genus
$O(m\,m!r^m)$ by Riemann–Hurwitz. A rational point of the smooth
open curve must be on a Frobenius-stable component since the
geometric components are disjoint. Each such component descends
to $\mathbb F_p$ and its smooth completion has at most
$p+1+2g\sqrt p$ rational points by Hasse–Weil.
For both curve formulas see [Ebin, Hur, Katz and Shchogolev, Theorems 1.6
and 2.2](https://www.math.colostate.edu/~pries/Preprints/00DecPreprints/05VIGRE.pdf).
Every ordered tuple of distinct grid roots has parameter in
$\mathbb F_p$ by (4). Its parameter survives the deletion since
no root is zero and the fibre is simple. It contributes exactly
$r^m$ points since $G=(\mathbb F_p^*)^r$. Division proves (5).

## 3. When there are too few good tuples

Let $N=n-h$, $\epsilon=1/1000$ and $\mathcal B$ be the bad locus
of interpolants in the $m$-dimensional affine space $B(0)=0$,
$\deg B\le m$. This is the zero set of the leading coefficient
times the discriminant, a nonzero polynomial of degree at most
$D=2m$. There are two possibilities.

* At least $\exp(-O(d\log(2d)))N^m$ ordered tuples are good.
* Some nonzero $B\in\mathcal B$ agrees with $g$ on at least
  $(1-\epsilon)N$ errors.

To prove this put $\alpha=\epsilon/(10D)$. A bad polynomial is
heavy if it agrees on at least $\alpha N$ errors. Distinct
polynomials agree together on at most $m$ sites. There are fewer
than $\lceil 2/\alpha\rceil$ heavy polynomials for large $n$,
since otherwise the union of that many agreement sets has size
at least $\lceil 2/\alpha\rceil\alpha N-
\binom{\lceil2/\alpha\rceil}2 m>N$.

Suppose the second case fails. Sample the first $d$ sites without
replacement from all errors if no heavy polynomial exists, or from
the agreement set of a fixed heavy polynomial otherwise. Each
selection imposes an affine hyperplane $B(u)=g(u)$. At every
step the sum of degrees of the components of the cut bad locus
is at most $D$ by Bézout. Each positive-dimensional component is
contained in at most $m$ of these site hyperplanes, since two
distinct polynomials on it must then agree there. Thus except
for probability at most $d D m/(\alpha N-d)=o(1)$, every
positive-dimensional component drops dimension at each step,
leaving at most $D$ points after $d$ cuts. If sampling inside a
heavy agreement set, also avoid the sites of simultaneous
agreement with any other heavy polynomial. This costs at most
$d\lceil 2/\alpha\rceil m/(\alpha N-d)=o(1)$. At most one
remaining polynomial is heavy. The union of their agreement sets
thus omits at least $\epsilon N-D\alpha N$ sites. There are
$\gg N$ choices for the last site outside that union and distinct
from the previous ones, yielding a good tuple. Since
$\alpha\gg1/d$, this proves the dichotomy.

Using (5) and $\binom n{h+m}\le 16^m\binom nh$, messages in the
first case contribute at most
$$
   \binom nh\exp(O(d\log(2d)))
                \left(\frac1{p^d}+\frac{\sqrt p}{n^{d+1}}\right).
                                                                  \tag{6}
$$
Indeed $p/r^m=p n^m/(p-1)^m$ and $N\gg n$.

## 4. The common rational function

In the second case $R=f+L_A/B$ agrees with the centre on all but
$\epsilon N+m$ sites, counting poles as disagreements. It has
numerator degree at most $h$ and denominator degree at most $m$,
since $\deg f<k$. All such messages and choices of $B$ give
**the same $R$**. Two choices agree on more than $h+m$ sites,
so cross multiplication proves equality. Write $S_0$ for its
agreement sites and $D_0$ for its monic denominator in reduced
form. The denominator is divisible by $X$ because $B(0)=0$
and $L_A(0)\ne0$.

Put $J=A\setminus S_0$ and $A'=A\cap S_0$. Then $J$ consists
precisely of the sites of $A$ where $B$ vanishes: at such a site
$R$ either has a pole or differs from $f$ by the nonzero ratio
of the first derivatives of $L_A,B$. Consequently for fixed $J$
the polynomial $B$ is $cD_0 L_J$ for a nonzero scalar $c$.
Writing $b=\deg D_0+|J|\le d+1$, we have
$$
                         D_0R=D_0 f+c^{-1}L_{A'}.             \tag{7}
$$
No root of $D_0$ lies in $S_0$. For each fixed $J$ we bound the
fraction of subsets $A'\subseteq S_0$ of size $h'=h-|J|$ that can
occur. These fractions combine with no multiplicative loss since
$$
 \sum_{J\subseteq G\setminus S_0}
                 \binom{|S_0|}{h-|J|}=\binom nh.
$$
Each hit set determines the message. We only need $|J|\le d$.

For $b\le d$, the leading coefficient in (7) determines $c$ and
the next $d-b$ coefficients of the monic $L_{A'}$ are fixed,
since $\deg(D_0 f)\le k-1+\deg D_0$. For $b=d+1$ no leading
constraint is used, but evaluating (7) at zero shows that $c$
has at most $n$ choices as $L_{A'}(0)$ is a signed product in $G$.
For each fixed $c$ the residue of $L_{A'}$ modulo $D_0 L_J$ is
fixed. Indeed differences of the messages vanish on $J$, so by
(7) differences of locators are divisible by $D_0 L_J$, even
when a pole remains after cancellation.

Let $F$ be the least common multiple of all Frobenius conjugates
of $D_0 L_J$, with $s=\deg F$. It lies in $\mathbb F_p[X]$.
All locator differences are over that field and hence divisible
by $F$. Thus we may prescribe one residue modulo $F$ whenever
the family is nonempty. It is invertible since any grid root
of $F$ already belongs to the original set of roots of $D_0 L_J$
and hence lies outside $S_0$.

If $s\ge d+2$, two distinct locators in a fixed class cannot have
$h'-d-2$ or more common roots. Their nonzero difference has degree
at most $h'-1$ and is divisible by $F$ and by the locator of
the common roots, which is coprime to $F$. Counting subsets of
size $h'-d-2$ inside the eligible $A'$ therefore gives fraction
at most
$$
          \binom{|S_0|-h'+d+2}{d+2}^{-1}
            \le \exp(O(d\log(2d)))n^{-d-2}
$$
per class, since $|S_0|-h'\gg n$. Even after summing over at most
$n$ choices for $c$, the cost has the size of (3).

## 5. Near-uniform distribution of bounded residues

Now $s\le d+1$. Put $l=\max(d-b,0)$. For a monic polynomial
$L$ coprime to $F$, consider the pair
$$
        \left(L\bmod F,\quad
               T^{\deg L} L(1/T)\bmod T^{l+1}\right).
$$
It belongs to the finite abelian group
$$
   H=(\mathbb F_p[X]/F)^*\times
   (1+T\mathbb F_p[T])\bmod T^{l+1}
$$
and is multiplicative in $L$. Evaluation at zero of the first
coordinate maps $H$ onto $\mathbb F_p^*$ since $X\mid F$.
Let $H_G$ be the inverse image of $G$. We show that for the
uniform $h'$-subset of $S_0$ every atom of the pair is at most
$$
                (1+o(1))\frac1{n p^{s+l-1}}.                \tag{8}
$$

The needed external input is the Riemann hypothesis for Hayes
characters, as stated in [Gorodetsky and Rodgers, Section 2.1.3, equation
(2.5)](https://arxiv.org/pdf/1909.03666#page=7).
For any nontrivial character $\chi$ of $H$, the sum on all monic
linear polynomials coprime to $F$ has absolute value at most
$(s+l-1)\sqrt p$. Indeed it is the first coefficient of the
corresponding polynomial $L$-function of degree at most $s+l-1$.
This description permits repeated factors of $F$ and arbitrary
$l\ge0$.

If $\chi$ is nontrivial on $H_G$, all twists by characters of
$\mathbb F_p^*/G$ composed with evaluation at zero remain nontrivial.
Averaging the twists with the sign needed to select $-G$ gives the
same bound $(s+l-1)\sqrt p$ for the sum on $X-u$ with $u\in G$
and $F(u)\ne0$. Since $d\sqrt p=o(n)$ and at most $\epsilon N+m$
sites are missing from $S_0$, the mean over $S_0$ has absolute
value at most $1/2$ for large $n$.

Choose sites first by independent Bernoulli bits of probability
$\rho=h'/|S_0|$, bounded away from zero and one. Write $z_u$
for the character at $X-u$. Conditioning on exactly $h'$ selected
sites gives mean character of the random locator bounded by
$$
 \frac{\sup_\theta\prod_{u\in S_0}|1-\rho+\rho e^{i\theta}z_u|}
           {\Pr(\operatorname{Bin}(|S_0|,\rho)=h')}
                       \le \exp(-\Omega(n)).
$$
Indeed take the coefficient of the size variable by Fourier
integration. The product is at most
$\exp(-\rho(1-\rho)(|S_0|-|\sum_u z_u|))$, and the size
probability is at least $1/(|S_0|+1)$ since $h'$ is a mode.
In Fourier inversion the characters trivial on $H_G$ therefore
cost at most $1/|H_G|$, and the rest together cost exponentially
little. Finally
$$
 |H_G|=\frac{n}{p-1}p^{s+l}\prod_{\pi\mid F}
             (1-p^{-\deg\pi})=(1+o(1)) n p^{s+l-1},
$$
where the product is over distinct monic irreducibles. There are
at most $s\le d+1$ of them, and $\log |H|=O(d\log n)=o(n)$.
This proves (8) uniformly.

For $b\le d$ we have $s+l\ge d$ and just one class. For $b=d+1$
we have $s=d+1$ and at most $n$ classes, giving at most
$(1+o(1))/p^d\le(1+o(1))/(np^{d-1})$. Thus in either case the
fraction is at most $(1+o(1))/(np^{d-1})$. This estimate was for
a fixed $J$ whose value determines which case applies. Summing
with the subset identity of Section 4 gives $(1+o(1))Z_d$.

## 6. Combining the bounds

Equations (3), (6) and the two cases of Section 4 give
$$
 \frac{L(k+d)}{Z_d}
 \le1+o(1)+\exp(O(d\log(2d)))
      \left(\frac{p^{d-1}}{n^d}+\frac np+
                           \frac{p^{d-1/2}}{n^d}\right).
$$
For fixed $d$ the parenthesis is bounded in the first regime of
(1), and tends to zero in the second. Under (2) the exponential
factor times the parenthesis still tends to zero. This proves
both assertions.
