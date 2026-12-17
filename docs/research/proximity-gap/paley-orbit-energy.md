# What a single exceptional Paley direction forces

Let $G$ be the group of a [projective direction](paley-response-images.md)
over $\mathbb F_p$ for an odd prime $p$. Work in the regular
orbit and identify it with $G$ by choosing an origin.
The group is abelian. It is the translation group, a split
torus or a nonsplit torus, and its regular orbit has
$p,p-1$ or $p+1$ points respectively. Use multiplicative
notation in all three cases.

Take nonempty sets $X,Y,J$ in these coordinates. Put
$$
 M=|X|,\quad n=|Y|,\quad r=|J|,\quad I=JY,\quad K=|I|/n,
 \qquad R(g)=|\{x\in X:gx\in Y\}|.
$$
Write $D(X,Y)=\|P_{X,Y}\|_{\rm op}/\sqrt{Mn}$ for the
normalized projective Paley norm. The two energies are
$$
 E=\sum_g R(g)^2,\qquad
 E_J=\sum_g\left(\mathbb E_{j,j'\in J} R(j(j')^{-1}g)\right)^2 .
$$
Always $E_J\le E\le Mn^2$ by Jensen, $\sum R=Mn$ and
$R\le n$. We show that a surviving large norm close to the
square-root length requires both energies to be nearly maximal.

**Written theorem.** For integers $k\ge1$ and even $q\ge2$
with $|I|^{2k}\ge p$,
$$
 \boxed{\quad
 D(X,Y)^{(8k+2)q+4}
  \ll_{k,q} K^{(4k+1)q}
       \left(\frac{\sqrt p}M\right)^{2q+1}
       \left(1+\frac{\sqrt p}{r^{q-1}}\right)
       \frac{E_J}{Mn^2}.
 \quad}                                                            \tag{1}
$$
In particular, for any fixed $\alpha>0$,
$$
 \begin{gathered}
 M=p^{1/2+o(1)},\qquad r\ge p^\alpha,\qquad
 K=p^{o(1)},\qquad D(X,Y)\ge p^{-o(1)}\\
        \Longrightarrow\qquad E\ge E_J\ge Mn^2p^{-o(1)} .
 \end{gathered}
$$
Indeed $|I|\ge r$ and we can fix $2k\alpha\ge1$ and
$(q-1)\alpha\ge1/2$. The estimate is for one prescribed
direction, including one selected after seeing both sets.
It complements the [sum over directions](paley-direction-mixing.md).

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOrbitEnergy.lean)
checks regrouping, the block moment inequality and contraction
of the squared mass under averaged permutations. It also
checks the Gram identity in (7) and the interpolations in
(5) and (8) via weighted power means. The image
extraction, matrix compression, complete character estimates
and integration are written arguments. A
[numerical probe](../../../scripts/probes/probe_paley_orbit_energy.py)
checks 2,304 signed examples for $p=3,5,7,11,13,17$ in
all three orbit types, including the dual weights in (5)
and the adjoint bound with the actual Gram moment.

The [signed estimates](#keeping-the-phases) have a further
consequence. At $M,n=p^{1/2+o(1)}$ with $r\ge p^\alpha$
and $K=p^{o(1)}$, testing individual characters on both
full sets after removing the vertex factors suffices for
a power saving with arbitrary complex weights. See (10).

## Compressing blocks while retaining both densities

Fix a unit vector on $Y$. For $0<t\le1$ let $h$ count its
absolute row responses on $X$ of size at least $t$ after
division by $\sqrt n$. Suppose $h>0$. Apply the
[image bound](paley-response-images.md#images-of-large-responses)
with $\rho=1/4$. Its proof only needs $|I|^{2k}\ge p$ since
the Gram moment uses the columns in $I$. It gives $U$ of size at least $h/2$ among
these rows and a target $S$ in the orbit with
$$
           |S|\ll_k p K^{4k}/(ht^{8k}),\qquad
           \#\{j\in J:jx\in S\}\ge r/2\quad (x\in U).
$$
In particular $\|P_{U,Y}\|_{\rm op}^2\ge t^2 hn/2$.

Represent $x\in U$ by all $(s,j)$ with $s=jx\in S$,
and $y\in Y$ by all $(i,j')$ with $i=j'y\in I$.
The multiplicity of each row is at least $r/2$ and that
of each column exactly $r$. Divide each vector entry equally
over its representations. This preserves the bilinear form
on the matrix with repeated labels. For unit vectors the
two squared norms after lifting are at most $2/r$ and $1/r$.

The $(s,i)$ block is a restriction of the matrix with rows
$J^{-1}s$ and columns $J^{-1}i$. Its normalized squared norm,
dividing the squared norm by $r^2$, is at most
$$
 w_{si}=\min\left(L_{i/s}^2,a_s b_i\right),\qquad
 L_g=D(J^{-1},gJ^{-1}),\quad
 a_s=\frac{|J^{-1}s\cap U|}r,\quad b_i=\frac{|J^{-1}i\cap Y|}r .
$$
The two bounds use projective covariance and the squared
Frobenius norm. Cauchy–Schwarz over the block indices
bounds the full squared norm of the matrix with repeats by
the sum of squared block norms. Applying the two vector
factors gives
$$
                      t^2hn\le4\sum_{s,i} w_{si}.                    \tag{2}
$$

## Keeping the distribution of positions

Put $C(g)=\sum_{s\in S:\,sg\in I}a_s b_{sg}$.
Then $C(g)\le \mathbb E_{j,j'\in J} R(j(j')^{-1}g)$.
Indeed after fixing the two multipliers we have $s=jx$,
$sg=j'y$, and $U\subseteq X$. Dropping the target
restrictions gives precisely the asserted upper bound.
In particular $\sum C^2\le E_J$.

For $l=q/2$, power means and $w_{si}^{l+1}\le a_s b_i L_{i/s}^q$
give
$$
 \begin{aligned}
  \left(\sum_{s,i}w_{si}\right)^{q+2}
      &\le (|S||I|)^q \left(\sum_g C(g)L_g^q\right)^2\\
      &\le (|S||I|)^q E_J\sum_g L_g^{2q}.                           \tag{3}
 \end{aligned}
$$
The [torus moment](paley-torus-translates.md) and
[translation moment](paley-sums-of-translates.md#shifted-matrix-moments)
give $B_q=\sum_g L_g^{2q}\ll_q \sqrt p+p/r^{q-1}$.
Keeping the order variable matters. For $2\le r=o(p^{1/6})$
one cannot claim $B_3\ll\sqrt p$ uniformly. Every block has
at least $r^2-r$ nonzero entries and rank at most $r$, so
$B_3\ge |G|(1-1/r)^3/r^3$.

By (2), (3), $|I|=Kn$ and the bound on $|S|$,
$$
       h^{2q+2} t^{(8k+2)q+4}
           \ll_{k,q} p^q K^{(4k+1)q} B_q E_J/n^2 .                  \tag{4}
$$
For clarity put $a=(8k+2)q+4$, $b=2q+2$ and let $T$ be
the right side of (1) without the implicit constant.
Then $h(t)/M\ll_{k,q}\min(1,T^{1/b}t^{-a/b})$.
Use a maximizing unit vector and integrate $2t h(t)/M$
on $[0,1]$. If $T<1$ split at $T^{1/a}$ and use $a>2b$
to get $D^2\ll_{k,q}T^{2/a}$. For $T\ge1$ the trivial
norm bound suffices. This proves (1).

## Keeping the phases

There is also a signed conclusion. Choose fixed unimodular
functions $a,b$ in orbit coordinates so that
$$
             P(x,y)=a(x)b(y)\varphi(y/x),\qquad |\varphi|\le1.
$$
For translations use the difference kernel. In the split
chart use $a(x)=\chi(x)$, $b(y)=1$, $\varphi(g)=\chi(1-g)$.
For the nonsplit torus take lifts in $\mathbb F_{p^2}^\times$
and extend $\chi$ on $\mathbb F_p^\times$ to a complex
character $\kappa$ of that cyclic group of lifts. Write
$[z,w]$ for the determinant in a fixed basis. Then take
$$
 \begin{aligned}
  a(x)&=\chi(N\widetilde x)\overline{\kappa(\widetilde x)},&
  b(y)&=\kappa(\widetilde y),&
  \varphi(g)&=\chi([1,\widetilde g])\overline{\kappa(\widetilde g)}.
 \end{aligned}
$$
The last expression is independent of the lift of $g$.
Multiplication by $\widetilde x$ has determinant its norm,
which proves the factorization. Other lift choices change
only the row and column signs.

Work with the normalized matrix
$A_{xy}=\varphi(y/x)/\sqrt{Mn}$. For a unit vector $v$ on $Y$
write
$$
 \eta(v)=n^{-1}\max_{\psi\in\widehat G}
            \left|\sum_{y\in Y}v_y\overline{\psi(y)}\right|^2 .
$$
In the original matrix this tests the column vector after
multiplication by $b$.

Here is a signed estimate that uses neither image extraction
nor the length condition on $I$. Take unit vectors $u,v$
supported on $X,Y$, extended by zero to $G$. Define
$$
 \begin{aligned}
 H(z,w)&=\mathbb E_{j\in J}
    \overline{\varphi(j^{-1}/z)}\varphi(j^{-1}/w),&
 b_z&=\sum_w|H(z,w)|^{2d},\\
 R_{u,v}(g)&=\sum_x\overline{u(x)}v(gx),&
 C(z)&=\mathbb E_{j\in J}
       \frac{\varphi((jz)^{-1}) R_{u,v}((jz)^{-1})}{\sqrt{Mn}}.
 \end{aligned}
$$
Here $d\ge1$ is an integer. Write $B=\sum_z b_z$. The
[complete Gram estimate](paley-mixed-participation.md#proof)
gives $B\ll_d p+p^2/r^d$. Indeed the column phases cancel
and the row phases have absolute value one. Enlarge to the
projective line, expand the moment on $J^{-1}$, count the
$O_d(r^d)$ even tuples, and apply the complete quadratic
character estimate to each remaining tuple.

The following inequality has constant one with the actual
value of $B$. For $\gamma=|\langle u,Av\rangle|$,
$$
 \boxed{\quad
 \gamma^{4d+2}\le \|C\|_1^{4d+2}
      \le K^{2d}\frac B M\|C\|_2^2
      \le K^{2d}\frac B{M^2}\frac{\|R_{u,v}\|_2^2}{n}.
 \quad}                                                            \tag{5}
$$
The first step uses $\sum_z C(z)=\langle u,Av\rangle$.
The last uses Jensen. The middle step retains the sign
inside the average over $J$.

To prove it, let $f$ be any complex function on $G$.
Inserting $i=jy$ and $x=iz$ gives
$$
 \sqrt{Mn}\sum_z C(z) f(z)
   =\frac1r\sum_{i\in I,j\in J}v(i/j)
       \sum_z\overline{u(iz)}\varphi((jz)^{-1})f(z).
$$
The sum of $|v(i/j)|^2$ over these pairs is $r$. Apply
Cauchy–Schwarz, then expand the squares of the inner sums.
For each $i$, the absolute row sum of $H$ restricted to
$X/i$ is at most $M^{1-1/(2d)}b_z^{1/(2d)}$ in row $z$.
Use symmetry of $|H|$ and $2|st|\le |s|^2+|t|^2$ to get
$$
 \left|\sum_z C(z) f(z)\right|^2\le\sum_z h_z |f(z)|^2,
 \qquad h_z=\frac{N_z}{n}\left(\frac{b_z}{M}\right)^{1/(2d)},
 \quad N_z=\sum_{i\in I}|u(iz)|^2 .
$$
Thus $C$ vanishes where $h_z=0$. Taking
$f(z)=\overline{C(z)}/h_z$ elsewhere and zero there gives
$\sum |C(z)|^2/h_z\le1$, with zero terms omitted.

Put $F_z=(b_z/M)^{1/(4d)}$ and $w_z=|C(z)|/F_z$ where
$F_z>0$, zero elsewhere. Since $\sum N_z=Kn$,
Cauchy–Schwarz gives $(\sum w_z)^2\le K$. Weighted power
means and another Cauchy–Schwarz give
$$
 \begin{aligned}
 (\sum w_z F_z)^{4d+2}
 &\le (\sum w_z)^{4d}(\sum w_z F_z^{2d+1})^2\\
 &\le K^{2d}\left(\sum |C(z)|^2\right)\sum F_z^{4d}.
 \end{aligned}
$$
This proves the middle inequality of (5).

Two consequences will be useful. By Parseval, since
$\widehat R_{u,v}=\overline{\widehat u}\widehat v$,
$$
 \frac{\|R_{u,v}\|_2^2}{n}
 \le \min\{\eta(v), (M/n)\eta_X(u)\},\qquad
 \eta_X(u)=M^{-1}\max_\psi|\widehat u(\psi)|^2 .
$$
Also for a maximizing singular pair with $D=D(X,Y)>0$,
$|u_x|\le1/(D\sqrt M)$ and $|v_y|\le1/(D\sqrt n)$
by the singular vector equations. Hence
$$
 D^4(Mn)^2\|C\|_2^2
 \le\sum_g\left(\mathbb E_j R(g/j)\right)^2
 \le\sqrt{E E_J}.
$$
Indeed the middle sum is the inner product of $R$ with
the twice averaged function defining $E_J$. Thus we also
get the following alternative to (1), valid for every $d$,
$$
 D^{8d+12}\le
 K^{4d}\left(\frac B{M^2}\right)^2\frac{E_J}{Mn^2}.
$$

## A signed Gram estimate on the other side

There is no need to assume that $X$ has small images.
For any unit vector $u$ on $X$, write
$\eta_X(u)=M^{-1}\max_{\psi\in\widehat G}|\widehat u(\psi)|^2$,
using zero extension and the unnormalized transform.
For every integer $d\ge1$,
$$
 \boxed{\quad
 \|A^*u\|^{4d}\ll_d K^{2d-1}
                \frac{p+p^2/r^d}{Mn}\,\eta_X(u).
 \quad}                                                            \tag{6}
$$
Unlike (5) this uses the product of the lengths. Its
advantage is that it tests the vector **opposite** the
side where we have transformations.

Use the same $H$ as in (5) and write
$$
             W(z,w)=\sum_{i\in I}u(iz)\overline{u(iw)} .
$$
Every $y\in Y$ occurs exactly $r$ times as $i/j$.
Enlarge the sum of the nonnegative squares to all pairs
$i,j$ and substitute $x=iz$ inside each response. This gives
$$
  Mn\|A^*u\|^2
   \le \sum_{i\in I}\mathbb E_{j\in J}
          \left|\sum_x u(x)\overline{\varphi((i/j)/x)}\right|^2
   =\sum_{z,w}H(z,w)W(z,w).
$$
We have $\sum |W|\le |I|\|u\|_1^2\le |I|M$. Keeping
the signs until after the sum over $i$ gives
$$
 \begin{aligned}
 \sum_{z,w}|W(z,w)|^2
 &=\sum_{i,i'\in I}\left|\sum_z u(iz)\overline{u(i'z)}\right|^2\\
 &\le |I|\sum_{g\in G}\left|\sum_xu(gx)\overline{u(x)}\right|^2\\
 &=\frac{|I|}{|G|}\sum_{\psi\in\widehat G}|\widehat u(\psi)|^4
 \le |I| M\eta_X(u).
 \end{aligned}                                                      \tag{7}
$$
The first inequality uses at most $|I|$ pairs at any
given ratio, and both subsequent steps use Parseval.
Hölder gives
$$
 (Mn\|A^*u\|^2)^{2d}
 \le \left(\sum |W|\right)^{2d-2}
              \left(\sum |W|^2\right)\left(\sum |H|^{2d}\right).
                                                                    \tag{8}
$$
Substituting $|I|=Kn$ proves (6). The same representation of
each column gives a [bound for transverse sets](paley-transverse-orbits.md).

## Reduction to tests by individual characters

In the regime $M=p^{1/2+o(1)}$, $r\ge p^\alpha$ for fixed
$\alpha>0$ and $K=p^{o(1)}$, a large norm implies that some
**single character input** already has large output. In
fact let $v$ be a top right singular vector, $D=\|A\|$,
and write $e_{\psi,Y}=\psi|_Y/\sqrt n$. Choose $d\alpha\ge1$. By (5) with a maximizing left
vector and by Parseval, if $D\ge p^{-o(1)}$ we can choose $\psi$ with
$|\langle v,e_{\psi,Y}\rangle|\ge p^{-o(1)}$. Applying the
singular value decomposition gives
$$
          \|A e_{\psi,Y}\|\ge D|\langle v,e_{\psi,Y}\rangle|
                                            \ge p^{-o(1)}.          \tag{9}
$$
This argument uses the maximizing vector. Correlation of a
general input with a character alone would not imply (9).

Suppose also $n=p^{1/2+o(1)}$. Put
$u=Ae_{\psi,Y}/\|Ae_{\psi,Y}\|$. Then
$\|A^*u\|\ge|\langle e_{\psi,Y},A^*u\rangle|=\|Ae_{\psi,Y}\|$.
Apply (6) with $d\alpha\ge1$. Consequently some character $\psi'$ has
$|\langle e_{\psi',X},u\rangle|\ge p^{-o(1)}$.
It follows that
$$
      D\ge p^{-o(1)}\quad\Longleftrightarrow\quad
        \max_{\psi,\psi'\in\widehat G}
        \left|\frac1{Mn}\sum_{x\in X,y\in Y}
            \overline{\psi'(x)}\,\varphi(y/x)\psi(y)\right|
                   \ge p^{-o(1)}.                                   \tag{10}
$$
The reverse implication is immediate. In particular a
power-saving bound on these character tests gives a power
saving for arbitrary weights in the stated regime. Only
$Y$ needs small enlargement. If $X$ also admits its own
transformations in this group, (6) applied to the adjoint
can replace (5) to reduce the exponents.

## One input character for unequal sizes

Continue to assume $M=p^{1/2+o(1)}$, $r\ge p^\alpha$ and
$K=p^{o(1)}$. There is a test for **any** column size $n$.
Put $f_\psi=Ae_{\psi,Y}$ and
$$
 Q_\psi=\sum_{g\in G}
    \left|\frac1n\sum_{x\in X\cap gY}
                    \overline{\psi(x)} f_\psi(x)\right|^2 .
$$
Then
$$
 D\ge p^{-o(1)}
       \quad\Longleftrightarrow\quad \max_\psi Q_\psi\ge p^{-o(1)}.
                                                                    \tag{11}
$$
Indeed (9) gives $\psi$ with $s=\|f_\psi\|\ge p^{-o(1)}$.
Use (5) on $u=f_\psi/s$ and $v=e_{\psi,Y}$. The pairing
is $s$, and $\|R_{u,v}\|_2^2/n=Q_\psi/s^2$, as follows
by replacing $g$ with $g^{-1}$ and factoring out a unit
character value. This proves the forward implication.
Conversely $Q_\psi\le\|f_\psi\|^2\le D^2$ by Cauchy–Schwarz,
since each $x$ occurs in exactly $n$ of the intersections.

In (10) the characters may also be taken with
$|\sum_{y\in Y}\psi(y)\overline{\psi'(y)}|\ge np^{-o(1)}$.
To see this, keep $u,v$ from the previous paragraph and put
$\lambda=\|R_{u,v}\|_2^2/(n)=Q_\psi/s^2$.
In the Parseval formula
$$
 \lambda=\sum_{\psi'}\frac{|\widehat u(\psi')|^2}{|G|}
                 \frac{|\widehat v(\psi')|^2}{n}
$$
the frequencies with second factor below $\lambda/2$
contribute at most $\lambda/2$. On the rest the sum of
the second factors is at most $|G|/n$. Hence one of them
has $|\widehat u(\psi')|^2\ge n\lambda/2$, enough for
(10) when $n/M=p^{o(1)}$. The second factor gives the
claimed constraint on the ratio.

There is a loss in passing from the local correlations to
global characters when $n\ll M$. Even with $K<2$ the
inequality $\|R_{u,v}\|_2^2/n\le(M/n)\eta_X(u)$ cannot
drop $M/n$ up to a constant. In additive coordinates take
$Y=J=[0,n)$, $v=\mathbf1_Y/\sqrt n$, and $X$ the union of
$L$ intervals $3jn+[0,n)$ for $0\le j<L$, $3Ln<p$.
Here $L$ is a power of two, $M=Ln$. Put $u=\pm1/\sqrt M$
on these intervals, constant on each. Every interval
gives at least $n/2$ distinct shifts of overlap at least
$n/2$, so $\|R_{u,v}\|_2^2/n\ge1/8$. Choose the signs as
the coefficients of $P_L$ given by $P_1=T_1=1$ and
$$
          P_{2l}=P_l+z^lT_l,\qquad T_{2l}=P_l-z^lT_l .
$$
On the unit circle $|P_L|^2+|T_L|^2=2L$ by induction.
Factoring out the interval sum therefore gives
$\eta_X(u)\le2/L$. This example concerns the last Fourier
inequality only. It gives no lower bound on $D$.

## How many twists must survive?

There is a further restriction on (10). Suppose
$M,n=p^{1/2+o(1)}$, $K=p^{o(1)}$, $r\ge p^\alpha$ and one
pair $(\psi',\psi)$ gives absolute value at least $p^{-o(1)}$.
Write $u=e_{\psi',X}$, $v=e_{\psi,Y}$,
$$
 T(\lambda)=\frac1{\sqrt{Mn}}\sum_g
       \varphi(g)R_{u,v}(g)\overline{\lambda(g)},\qquad
 \mu(\lambda)=\mathbb E_{j\in J}\lambda(j).
$$
Then $T(\lambda)$ is exactly the test with both characters
multiplied by $\overline\lambda$. For at least
$p^{1/2-o(1)}$ different $\lambda$ we have simultaneously
$$
              |\mu(\lambda)|\ge p^{-o(1)},\qquad
              |T(\lambda)|^2\ge (r/M)p^{-o(1)} .                      \tag{12}
$$
Indeed Parseval applied **before** Jensen in (5) gives
$$
 |T(1)|^{4d+2}\le
 \frac{K^{2d}B}{M|G|}
          \sum_\lambda|\mu(\lambda)|^2 |T(\lambda)|^2.
$$
Take $d\alpha\ge1$. The sum on the right is therefore
at least $p^{1/2-o(1)}$. The separate sums of the two
squared factors are $|G|/r$ and at most $|G|/M$ by
Parseval and $\|R_{u,v}\|_2^2\le n$. Discard terms where
one factor squared is below a quarter of the joint sum
divided by the sum of the other squared factor. At least
half the joint sum remains and each term is at most one.
This proves (12). In particular if $r=p^{1/2+o(1)}$ all
these pairs still give large tests.

On subgroup cosets the large family is automatic. Every
character trivial on the subgroup preserves the absolute
value of the original test. Counting surviving twists
therefore still permits the arithmetic exception below.

## What remains for subgroup cosets

Take a split subgroup $H\subset\mathbb F_p^\times$ and
$X=H$, $Y=cH$, $J=H$. Then $K=1$ and $E_J=E=|H|^3$.
Here the elementary diagonalization on $H$ gives exactly
$$
        D(H,cH)=\max_{\psi\in\widehat H}
                     |H|^{-1}\left|\sum_{h\in H}\psi(h)\chi(h-c)\right|.
$$
To see this multiply column $ch$ by $\chi(h)$, obtaining
a kernel depending only on the ratio of the two subgroup
indices. Ordinary character orthogonality diagonalizes it.
If $|H|\asymp\sqrt p$, the image condition and the energy
requirement hold identically, and cancellation in this
last expression for every prescribed $c$ is still needed.

The [conjugation estimate](paley-direction-mixing.md#from-response-intersections-to-a-squared-norm-bound)
does not remove this case. For $M=|H|\le\sqrt p$ and any
$t$ maps $u_i$ with distinct conjugates of the dilation
group, $|u_iH\cap u_jH|\ll M^{2/3}$ for $i\ne j$. Indeed
$u_j^{-1}u_i$ cannot be a scaling or a scaled reciprocal.
Apply [the fractional-linear subgroup bound](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean)
with $u=\lfloor M^{1/3}\rfloor$. Its characteristic
condition holds since $u^2-1+M(u-1)=O(M^{4/3})=o(p)$.
Thus for $V=|\bigcup u_iH|/M$, Cauchy gives
$1\le V/t+O(VM^{-1/3})$. In the polynomial-size regime
we can take the loss exponent of that estimate so small
that $O(M^{-1/3})\le p^{-6\delta}$. If $\sqrt V p^{-3\delta}$
is below one it dominates $Vp^{-6\delta}$, and otherwise
it already exceeds or equals one. So the right side of
the conjugation estimate is at least one even for the
best choice of these maps.
