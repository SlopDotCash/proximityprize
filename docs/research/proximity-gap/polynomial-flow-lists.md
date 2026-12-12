# Polynomial flows among the common fourth-order factors

Use the prime fields, arbitrary injective grids, positive widths and
interpolation profiles of the [codimension-two reduction](codimension-two-jets.md).
Write $K=F(X)$ after packing the rows. Consider a repeated common
fourth-order factor that can be written over $K$ as
$$
                         Y_4-P(Y_0,Y_1,Y_2,Y_3).
$$
Call this a polynomial flow. The coefficients of $P$ can be arbitrary
rational functions of $X$. Write $d$ for the total jet degree of the
factor, and $w$ for its derivative weight, so $d\ge1$ and $w\ge4$.

## Removing polynomial flows from the obstruction

At each of the four error counts in the table below, an over-budget
list forces **more than $10^{34}$ words on factors of a restricted
form**, even when the exceptional factors are of several types.
Each such word must solve a factor $G$ of total jet degree $d\ge3$
and last degree $t=\deg_{Y_4}G\ge1$ such that
$$
 \boxed{\quad d<2t\quad\text{or}\quad
              [Y_4^t]G\text{ depends on }Y_0.\quad}
$$
In particular, for $t=1$ the leading coefficient must depend on
$Y_0$. This rules out polynomial flows as obstructions.

The short proof uses the fact that a common factor of the full
interpolation kernel is constrained at *every* site. If its leading
coefficient is independent of $Y_0$, local contact forces enough
multiplicity in that coefficient to construct a replacement using
only $X,Y_0$. The calculations later in this note give independent
checks using Taylor coefficients and pole sites.

### Replacing a factor

Set $D=k-1$. For nonzero $B$ over $F[X]$ with jet variables, write
$\Delta(B)$ for the largest $X$-degree plus $D$ times total jet degree
of a monomial. At a site $a$ with received symbol $y$ let $g_a(B)$
be the order in $T$ of the substitution
$$
 X=a+T,\qquad Y_0=y+TU_0,\qquad
             Y_i=U_{i-1}+T U_i\quad(1\le i\le4).
$$
This is the [local contact substitution](frobenius-jet-lists.md#1-all-mixed-partials-vanish).
It is invertible over $F(T)$ on the jet variables, so the order is
finite. The order at each site, $\Delta$, total jet degree and
derivative weight all add under multiplication.

Suppose an exceptional factor $G$ has $d\ge2t$ and leading
coefficient independent of $Y_0$. Use its primitive representative
over $F[X]$. Write $[Y_4^t]G=q(X)S(X,Y_1,Y_2,Y_3)$, extracting
the scalar content $q$ so that $S$ is primitive. The local order
of $S$ is zero at every site since $S(a,U_0,U_1,U_2)$ is nonzero
by primitivity.

Choose a nonzero interpolant having the **least** multiplicity of
$G$ among the nonzero interpolants. It has the form $GQ$ with $Q$
over $F[X]$ by Gauss's lemma. If we can replace $G$ by a nonzero
$B$ coprime to $G$ with no larger $\Delta$, total jet degree or
derivative weight and with $g_a(B)\ge g_a(G)$ at every site, then
$BQ$ still belongs to the full interpolation kernel. This uses the
complete partition support in the
[codimension-two reduction](codimension-two-jets.md#interpolation-and-notation).
The multiplicity of $G$ drops by one, a contradiction.

At a site write $g=g_a(G)$ and $\epsilon=\operatorname{ord}_a q$.
The coefficient of $U_4^t$ in the contact substitution is $T^t q(a+T)$
times the substituted $S$, so its order is $t+\epsilon$.
We claim
$$
                  \epsilon\ge g-\min(t,\lfloor g/5\rfloor).       \tag{R}
$$
Indeed change free coordinates to $Y_1,\ldots,Y_4,U_4$ and write
$$
                 Y_0=y+TY_1-T^2Y_2+T^3Y_3-T^4Y_4+T^5U_4.
$$
This change is invertible over $F[T]$ and preserves the order.
In these coordinates the coefficient at $T^h$ has $U_4$-degree
at most $\lfloor h/5\rfloor$. On returning to the old coordinates,
every further power of $U_4$ costs at least one additional $T$ since
it comes from $Y_4=U_3+TU_4$. Thus
$$
 t+\epsilon\ge\min_{h\ge g}\{h+\max(0,t-\lfloor h/5\rfloor)\}
              =g+\max(0,t-\lfloor g/5\rfloor).
$$
The expression being minimized is nondecreasing. This proves (R).

Seek $B$ in $X,Y_0$ of $Y_0$-degree at most $2t$ and
$\Delta(B)\le\Delta(G)$. Its space has dimension
$$
 \sum_{j=0}^{2t}\max(0,\Delta(G)+1-jD)
   \ \ge\ (2t+1)(\Delta(G)+1-tD).
$$
This lower bound remains valid when some widths are negative. At
each site, order at least $g$ imposes at most
$r(g)=\sum_{j=0}^{2t}\max(0,g-j)$ linear conditions by expanding in
$X-a,Y_0-y$. By (R) we have
$$
 r(g)=
 \begin{cases}
   (2t+1)(g-t) & g\ge 2t,\\
   g(g+1)/2 & g<2t
 \end{cases}
 \quad\le\quad (2t+1)\epsilon .
$$
In the second case use $\epsilon\ge4g/5\ge g/2$.
Since $\Delta(G)\ge tD+\deg q\ge tD+\sum_a\epsilon_a$,
there is a surplus of at least $2t+1$. A nonzero $B$ thus exists,
has derivative weight zero and is coprime to $G$ because $t>0$.
This is the forbidden replacement.

### Mixtures of exceptional factors

The [exceptional-hit argument](exceptional-hits.md) leaves more than
$10^{34}$ words each solving a regular exceptional factor of degree
at least three with fewer than $A/10000$ hits at sites of nonzero
separant. The [verifier](../../../scripts/probes/fourth_order_lists/polynomial_flow.py)
checks the strict slack beyond $10^{34}$ with the charge for factors
of degree at most two and for the words with many regular hits.
Consequently each of the remaining words has a witness satisfying the
boxed alternative. This argument
applies separately to each witness in an arbitrary mixture.

### A necessary condition for every exceptional factor

Let $G$ be any exceptional irreducible factor involving $Y_4$,
including arbitrary powers of that variable. Write
$\partial_{Y_4}G=q(X)S$ with $S$ primitive.
The derivative is nonzero since the characteristic exceeds the degree.
Put $\epsilon_a=\operatorname{ord}_a q$, $u_a=g_a(S)$ and
$g_a=g_a(G)$. Differentiating the substituted polynomial in $U_4$
gives $T$ times the substituted $\partial_{Y_4}G$. Thus
$g_a\le u_a+\epsilon_a+1$, with strict inequality if $g_a<5$.
Let $E=\Delta(G)-\Delta(S)\ge D+\deg q$.
Replace $G$ by $SB$ with $\deg_{Y_0}B\le1$, $B$ bivariate and
$\Delta(B)\le E$. Differentiation saves at least one jet, four
units of derivative weight and $D$ units of coarse degree.
Here $SB$ may involve $Y_4$, but it is coprime to $G$ because both
factors have strictly smaller degree in that variable. The same
minimum-multiplicity contradiction applies. The contact required of $B$
is $b_a=\max(0,g_a-u_a)$.

Let $r$ count sites where $g_a=u_a+\epsilon_a+1$, and $p_0$ count
the other sites with $\epsilon_a>0$. The total number of conditions
is at most $\sum_a[b_a+(b_a-1)_+]\le2\sum_a\epsilon_a+r-p_0$.
Comparison with the dimension $2(E+1)-D$ therefore forces
$$
                  r\ge k+1+p_0+2(E-D-\sum_a\epsilon_a).          \tag{S}
$$
Equality $g_a=u_a+\epsilon_a+1$ occurs precisely when the
leading contact form depends on $U_4$, since its degree is below
the characteristic. Hence at least $k+1$ sites must have this
dependence, and in particular contact order at least five.

## Supplementary tests for polynomial flows

The rest of the note derives independent bounds without using
replacement. They record what follows from the polynomial flow
itself and from restricting the list to its pole sites.

The following are necessary conditions on an **over-budget** list
if all its exceptional common factors are polynomial flows.

| Rate | Errors | Degree $D$ | Weights still possible at degree $D+1$ | Weight $w_0$ |
|---|---:|---:|---|---:|
| 1/2 | 349,771,139 | 3 | 7, 8 | 4 |
| 1/4 | 598,338,898 | 5 | 7 through 18 | 4 |
| 1/8 | 761,205,828 | 6 | 10 through 12 | 5 |
| 1/16 | 866,772,171 | 9 | 12 through 18 | 5 |

* Some factor must have degree at least $D+2$, or degree $D+1$ with
  derivative weight in the displayed range.
* Some factor must have derivative weight greater than $w_0$,
  regardless of its total degree.

These two conclusions may have different witnesses. Their independent
proof counts the whole collection at once, without using (R). The [exact verifier](../../../scripts/probes/fourth_order_lists/polynomial_flow.py)
checks the table using the [pinned incidence estimate](pinned-incidence.md).
The reduction is a written proof.

## Counting trajectories with a polynomial chart

Write $\alpha=A/n$ and $R=kn/A$. We express costs in units of $R^4$.
On $K[Y_0,\ldots,Y_3]$ use the derivation
$$
 \mathcal D=\partial_X+\sum_{i=0}^2(i+1)Y_{i+1}\partial_{Y_i}
                          +4P\partial_{Y_3}.
$$
Define $c_j=\mathcal D^jY_0/j!$ for $0\le j\le k$. The characteristic
in these profiles exceeds $kd$ and the integer weights below.
In particular $c_i=Y_i$ for $i\le3$, and $c_4=P$. Substituting the
Hasse jets of an actual solution commutes with differentiation by
the chain rule. Thus these are precisely its Taylor coefficients at
the transcendental centre, and $c_k=0$ on every solution.

Give $Y_i$ positive integer weights $s_i$. Suppose a positive integer
$b$ satisfies
$$
 s_0\le b,\qquad s_{i+1}-s_i\le b,\qquad
                    \deg_s P\le s_3+b.                         \tag{1}
$$
The derivation raises weight by at most $b$, so $\deg_s c_j\le(j+1)b$.
The chart sending four initial values to the polynomial with Taylor
coefficients $c_0,\ldots,c_{k-1}$ retains all four initial values.
Pull back by $Y_i=\lambda_i+z_i^{s_i}$ with shifts avoiding the
listed coordinates. This preserves finite fibres and gives $\prod s_i$
lifts of each listed jet. Every affine condition on the first $r$
coefficients now has ordinary degree at most $rb$.
The [incidence lemma](pinned-incidence.md#the-incidence-lemma)
on the projective closure bounds the normalized cost by
$$
                           \frac{b^4}{\prod_i s_i}.               \tag{2}
$$

If $c_k$ is a nonzero polynomial and $s_3\le3b$, there is a further
factor of $\alpha$ in (2). Indeed
$\deg_s c_k\le s_3+(k-3)b\le kb$. First impose $c_k=0$,
a proper cut of degree at most $kb$ after pullback. Apply incidence
in dimension at most three on its components. The resulting numerator
is at most $kb(bR)^3=\alpha(bR)^4$. A nonzero constant $c_k$ gives
no solutions. The weights used to show that $c_k$ is nonzero can
differ from those used in the count.

For a purely affine equation, the chart itself is affine in the initial
values. Applying the [ordinary incidence argument](weighted-separant-lists.md#the-incidence-estimate)
with degree one gives at most $\prod_{i=1}^4(n-k+i)/(A-k+i)$ solutions
before normalization.

## When the extra cut is available

For $d\ge3$ consider each monomial of $P$, with total degree $e$ and
power $h$ of $Y_3$. There are two cases.

If $2e+(d-1)h\le2d$ for every monomial, use weights $(2,2,2,d+1)$
and $b=d-1$. These obey (1) and give normalized cost at most
$$
                         C_0(d)=\frac{(d-1)^4}{8(d+1)}.          \tag{3}
$$

Otherwise put
$$
                   t=1+\min_{h>0}\frac{d-e}{h}<\frac{d+1}2 .
$$
Use weights $(1,1,1,t)$, clearing denominators if needed. The top
part $Q$ of $P$ has weight $d$ and depends on $Y_3$. Indeed
$e+(t-1)h\le d$ with equality for a minimizing monomial.
In the derivation, $4Q\partial_{Y_3}$ raises weight by $d-t$,
strictly greater than the increase of any other term, which for
the linear shifts is at most $t-1$. Hence the highest-weight part
of $k!c_k$ is
$$
                         4!\,(4Q\partial_{Y_3})^{k-4}Q.
$$
To see it survives, let $a=\deg_{Y_3}Q\ge1$. The successive degrees
in $Y_3$ are $a+j(a-1)$, and each such degree used as a multiplier
is positive and below the characteristic. The expression is nonzero.
This proves the extra cut in the second case.

## A test using only two degrees

For $d\ge3$ use $s_i=u+ij$ and $b=(d-1)u+(w-3)j$ with $u>0$,
$j\ge0$ integers. These satisfy (1) since $\deg_s P\le du+jw$.
Also $s_3\le3b$. Let
$$
 C(d,w)=\min_{(u,j)}
 \frac{((d-1)u+(w-3)j)^4}{\prod_{i=0}^3(u+ij)},
$$
taking the minimum over $(1,0),(8,1),(4,1),(2,1),(1,1)$ and
$(w-3,3(d-1))$. By the two cases a valid normalized bound is
$$
               B(d,w)=\max\{\alpha C(d,w),\min(C(d,w),C_0(d))\}.
$$
For $d\le2$ put $B(d,w)=1$ by (1) with all weights and $b$ equal to one.

Let $Z$ be the bound off the exceptional factors in the
[codimension-two calculation](codimension-two-jets.md#counting-the-sections)
with the [pinned improvement](pinned-incidence.md#how-to-apply-the-lemma).
The sum of $w$ over distinct exceptional factors is at most
$W_*=\lfloor W/l\rfloor$, and the corresponding sum of $d$ is at
most $v_*=\lfloor v/l\rfloor$. For the first conclusion the verifier
checks
$$
 Z+R^4 W_*\max_{d,w} B(d,w)/w < \lfloor P_{\rm BLS}/2^{128}\rfloor
$$
over $1\le d\le D+1$, $4\le w\le\max(4,3d)$, omitting precisely
the indicated exceptions at $D+1$. This bounds the union of all the
remaining factors within budget. A failed numerical test at an
exception gives no construction.

For the second conclusion the last weight pair alone gives
$$
 B(d,w)\le\frac{128}{81}(w-3)^3 d .
$$
Indeed for $d\ge3$ its numerator is $[4(d-1)(w-3)]^4$ and the
denominator is at least $6(w-3)[3(d-1)]^3$. The two smaller degrees
also satisfy the inequality. The verifier independently checks
$$
 Z+R^4\frac{128}{81}(w_0-3)^3 v_* < \lfloor P_{\rm BLS}/2^{128}\rfloor.
$$
Thus even very high powers of $Y_0$ can be harmless when the total
derivative weight of each factor stays small.

## One factor has poles across almost the entire grid

In the first conclusion above there is a much stronger restriction on
the **same** witness. Write $P=H/q$, $H\in F[X,Y_0,\ldots,Y_3]$,
$q\in F[X]$ with no common polynomial factor in $X$. For each factor
let $S$ consist of its pole sites with the following exception. Omit a
simple pole $a$ if, for the symbol $y$ received there,
$H(a,y,Y_1,Y_2,Y_3)$ is identically zero. This defines a subset of
the grid determined solely by the factor and the received word.

An over-budget list with only polynomial flows as exceptional factors
has more than $10^{36}$ words, each solving a factor that meets the
first degree restriction above and has at least the indicated number
of sites in $S$. Each such word has **at most 99 agreements outside
its factor's set $S$**. The factor may depend on the word.

| Rate | Minimum size of $S$ | $W'$ | $v'$ | $c'$ | $B'$ | $h'$ | $b'$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 1,066,366,562 | 4535 | 10200 | 1234 | 10820 | 21 | 45 |
| 1/4 | 1,051,942,667 | 6199 | 13440 | 1603 | 15002 | 25 | 43 |
| 1/8 | 1,038,896,582 | 7700 | 17659 | 1916 | 18173 | 28 | 49 |
| 1/16 | 1,031,931,248 | 9280 | 23374 | 2212 | 21716 | 31 | 60 |

### The chart at a hit

At a site $a\notin S$, prescribe $c_0=y$ and work with $T=X-a$.
At an ordinary site use $P$ directly. At an omitted simple pole
introduce $V=(f(a+T)-y)/T$ and write the right side as
$$
 \frac{H(a+T,y+TV,Y_1,Y_2,Y_3)/T}{q(a+T)/T}.
$$
The numerator is polynomial and the denominator a unit at $T=0$.
This is the [specialization at a singular hit](exceptional-hits.md#looking-at-the-actual-agreement-site)
for a polynomial flow. Every hit under consideration solves the
corresponding equation of formal series.

The three free coordinates $c_1,c_2,c_3$ have weights $1,2,3$.
Take $\beta=w-2$. We claim that for $j\ge1$ the coefficient $c_j$
has weight at most $3+(j-3)\beta$ when $j\ge4$, and that a prefix
of length $r$ costs at most $r\beta$. Indeed at offset $s$ in
the equation the left side is $\binom{s+4}4 c_{s+4}$. The right
side uses only coefficients through $c_{s+3}$. By induction the
coefficient at offset $u$ of slot $Y_i$ costs at most $i+u\beta$,
including $Y_0$ since $y$ is fixed. Slot $V$ costs at most $1+u\beta$.
At an omitted pole the coefficient at offset $j$ before slot
substitution has weight at most $w+j+1$ since every factor $V$ came
with $T$ before dividing out a single power. Thus the full right side
costs at most
$$
          \max_{0\le j\le s}\{w+j+1+(s-j)\beta\}
                     =w+1+s\beta=3+(s+1)\beta .
$$
The recurrence proves both assertions. With ordinary sites alone one
can take $\beta=w-3$ instead.

The finite power substitution gives six lifts per word. Remove the
centre site and apply pinned incidence on the remaining $n-1$ sites,
requiring $A-1$ agreements. Summing over at most $n$ centres, the
number of words solving this factor with at least 100 agreements
outside $S$ is at most
$$
         L(w)=\frac{n(w-2)^3}{600}
                        \left(\frac{k(n-1)}{A-1}\right)^3 .       \tag{4}
$$

### Using just the pole sites

Let $n_0$ be one less than the displayed minimum for $S$. When
$|S|\le n_0$, extend $S$ arbitrarily to $n_0$ grid sites. Every
remaining word under consideration must have at least $A'=A-99$
agreements there. Restriction preserves distinctness since $n_0\ge k$.

Use the [order-three compression theorem](frobenius-jet-lists.md)
on this smaller grid with unchanged $k$, parameters from the table,
$m'=7600$, and strict cutoff $L'=m'A'-h'(A'-k+1)$. Use $c'$ as the
last exponent cap and $B'$ in the
[extra support inequality](hilbert-slices.md#an-additional-inequality-on-the-derivative-exponents).
The verifier checks positivity of all widths and recomputes the source
count $D'$ and rank bound $R'$ with
$n_0R'<D'\le(n_0+1)R'$. Let $Q'$ be the resulting pinned list charge.
For convenience the verifier uses the larger $n/A'$ in place of
$n_0/A'$ in all its incidence factors.

To finish, let $\lambda$ be the maximum of $B(d,w)/w$ in the first
degree test. For factors covered by that test charge all their words
by $R^4\lambda w$. For the others charge (4), adding $Q'$ if their
pole set has size at most $n_0$. Counting a word more than once
can only increase the bound. The verifier checks
$$
 Z+W_*\max\left(R^4\lambda,\
          \max_{4\le w\le W_*}\frac{Q'+L(w)}{w}\right)
          +10^{36}<\lfloor P_{\rm BLS}/2^{128}\rfloor .
$$
Every uncounted word solves an exceptional factor, which must therefore
meet all the claimed conditions. This establishes the separate concentration test without using (R).
