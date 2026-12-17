# Exact sampling from unusually large Paley sign cells

The [two-pole argument](paley-pole-marginals.md) loses a
multiple of the square root of the target size. Here we
can go **above** the expected cell size, handle any fixed
number of sampled labels and allow the two original sets to
occupy almost the whole field. The poles only need to avoid
the retained labels. This distinction is necessary when the
two disjoint parents together contain $p-1$ elements.

## The result

Fix an integer $d\ge2$, $0<\beta<1/(4d)$ and $\eta>0$.
Let $m=\lceil p^\beta\rceil$, let $X,Y$ be arbitrary disjoint
$n$-sets in $\mathbb F_p$ with $n\ge m p^\eta$ and fix a
[balanced square cover](paley-square-cover.md#the-test) with
both progressions of length $O(\sqrt p)$. There is a constant
$c>0$ depending only on these fixed parameters such that
for all sufficiently large $p$ we can use any $k\ge0$ with
$$
                        n2^{-k}\ge m-c\sqrt{m\log p}.                \tag{1}
$$
There is a probability law on $m$-subsets $U\subset X,V\subset Y$
and $k$ distinct poles outside $U\cup V$ satisfying all of the
following.

* Under each inversion $x\mapsto1/(x-r)$, the retained
  difference grid has distinct entries, both square-cover
  multiplication maps are injective and every edge sign is
  preserved. The inversions all use the same original $U,V$.
* For every $D\subset X,E\subset Y$ of sizes $i,j\le d$,
  $$
       \Pr(D\subseteq U,\ E\subseteq V)
                    =\frac{(m)_i(m)_j}{(n)_i(n)_j},                 \tag{2}
  $$
  where $(t)_i$ denotes a falling factorial.

One may prescribe a different word of $k$ signs for every
original label if the corresponding vertex switches are allowed.
For preservation we use $+1$ on rows and $\chi(-1)$ on columns,
where $\chi$ is the quadratic character. The full distribution
on subsets need not be uniform.

The main point is to get (2) **exactly** even though we can
require both retained counts to beat their means. We compare
sign patterns on bounded numbers of labels. For an arbitrary
score concentrated on very few labels, a small probability of
failure need not mean a small contribution to the score.
The normalization below separates such labels before estimating
the failure probability.

## Setup and comparison of sign words

Write $h=2d$, $L=\log p$. Increase $k$, if necessary, to
$b=\max(k,\lfloor\log_2(n/m)\rfloor)$, prescribing any additional
signs. We will discard the extra poles at the end. Put
$$
      q=2^{-b},\qquad \lambda=nq,\qquad
      m-c\sqrt{mL}\le\lambda\le2m.
$$
In particular $q\le2p^{-\eta}$ and $b\asymp L$.

Choose $b$ independent uniform poles in the field. For label
$i$ and pole $r_\ell$ let $z_{\ell i}$ be $\chi(i-r_\ell)$
times its requested sign, completed by $-1$ when $i=r_\ell$.
Put $w_i=1$ when every sign at $i$ is $+1$ and $w_i=0$
otherwise. Use $\mathbb E$ for this law and $\mathbb E_0$
for the model of completely independent fair signs. In the
latter model the $w_i$ are independent Bernoulli variables
of mean $q$. Define
$$
      Z_i=\frac{w_i-q}{\sqrt{q(1-q)}},\qquad
      T=\left(n^{-1/2}\sum_{i\in X}Z_i,\ n^{-1/2}\sum_{i\in Y}Z_i\right).
$$

For $l$ distinct labels, each prescribed pattern at one pole
has probability $2^{-l}+O(l/\sqrt p)$. Expand the sign indicators
and use the [complete tuple bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean)
on each nonempty product, allowing $l$ changed values at the
labels themselves. Multiplying over the poles and dividing
by the analogous estimate for any fixed number of conditioned
words gives the following rule. Uniformly after fixing at
most $2h$ complete words, for any function $J$ on $l$
other words,
$$
   |\mathbb E J-\mathbb E_0J|
       \ll_h b(l+1)2^l p^{-1/2}\mathbb E_0|J|                       \tag{3}
$$
when $b(l+1)2^l=o(\sqrt p)$. Both expectations here and in
conditional comparisons below use the same fixed words.
The bound is relative on each individual pattern, including
very rare ones.

## A test for a separating score

As in the [convex separation argument](paley-pole-marginals.md#a-separating-score)
it suffices for each nonzero real $d$-by-$d$ score
$$
  F=\sum_{\substack{D\subset X,\ E\subset Y\\|D|=|E|=d}}
       c_{DE}\prod_{i\in D\cup E}w_i,\qquad \sum c_{DE}=0,
$$
to find a valid outcome of positive score with at least $m$
eligible labels per side. Uniform thinning then preserves
positivity in expectation. Both the dimension and the score
can depend on $p$. In the independent model
$\mathbb E_0[F\mid T]=0$ by exchangeability within the sides.

Use $Z_S=\prod_{i\in S} Z_i$ as orthonormal coordinates on the
multilinear polynomials of degree at most $h$ in the $w_i$.
Normalize $F=\sum a_SZ_S$ so that it is on the boundary of the
convex hull of the following polynomials.
$$
 q^{-|R|/2}Z_R P,\qquad |R|\le h,\quad
 P=\sum_{\substack{S\cap R=\varnothing\\|S|\le h-|R|}} p_S Z_S,
                    \qquad \sum_S p_S^2\le1 .                      \tag{4}
$$
The hull is compact, symmetric and contains the Euclidean
unit ball by taking $R$ empty. A supporting functional $g$
has, on normalizing its support value to one,
$$
       \sum_S a_S g_S=1,\qquad
       \sum_{S\supseteq R}g_S^2\le q^{|R|} \quad(|R|\le h).          \tag{5}
$$
Indeed the second inequality is precisely the bound of one
on each family (4), by maximizing over the coefficients of $P$.

To test $F$, retain only terms involving many poles in the sign
expansion of $Z_i$. For $J\subseteq[b]$ put
$z_{J,i}=\prod_{\ell\in J}z_{\ell i}$. Choose a fixed $\xi>0$ so small that $h(\beta+\xi)<1/2$.
Set $l_0=\lceil c_0 b\rceil$ for a sufficiently small fixed
$c_0\in(0,1/4)$
and let $\rho$ be the fraction of nonempty subsets of $[b]$
of size at least $l_0$. Write
$$
 Z_i=\frac{\sum_{J\ne\varnothing}z_{J,i}}{\sqrt{2^b-1}},\qquad
 V_i=\frac{\sum_{|J|\ge l_0}z_{J,i}}{\rho\sqrt{2^b-1}},\qquad
 G=\sum_S g_S\prod_{i\in S} V_i .
$$
We choose $c_0$ so that the number of discarded masks is at
most $p^\xi$ using $\binom bj\le(eb/j)^j$ and $b=O(L)$.
We may assume $\xi<\eta/2$. Then $1-\rho=O(qp^\xi)$.
In particular $\mathbb E_0|V_i|\ll p^\xi\sqrt q$ by subtracting
the discarded terms from $Z_i$ and using
$\mathbb E_0|Z_i|\le2\sqrt q$.
In the independent model $V_i$ has mean zero and equals
$Z_i$ at the all-positive word. Consequently
$\mathbb E_0[V_i\mid w_i]=Z_i$, $\mathbb E_0FG=1$ and
$\mathbb E_0(V_i-Z_i)^2=\rho^{-1}-1$.

A label appearing only once, through one factor $V_i$, forces
at least $l_0$ active poles in each sign monomial. At those
poles its sign cannot cancel. For products of $j$ coordinates
$Z_i,V_i$ with $j=O(L)$ on unfixed labels, every such monomial
therefore costs at most $(C_h(j+1)/\sqrt p)^{l_0}$, by independence
across poles and the tuple bound. Prescribing the bounded
number of fixed words merely requires expanding those sign
indicators at each active pole. The absolute coefficient sum
of each coordinate in the sign basis is $O(q^{-1/2})$.
We will use this strong estimate for singletons and (3) for
the other terms.

## Uniform weighted bounds

In either model, after fixing the complete words on any $R$
from (4), the conditional second moment of $P$ is bounded and
the conditional fourth moment of $G$ is bounded. All constants
below may depend on $d,\beta,\eta$.

First, for coefficient arrays $u,v$ supported on subsets of
size at most $h$ and of bounded Euclidean norm,
$$
  \sum_{S,T}|u_Sv_T|q^{|S\triangle T|/2}\ll_h(1+nq)^h .                \tag{6}
$$
Fix the sizes and the intersection size $r$. For each common
$r$-set sum over the two unshared parts by Cauchy–Schwarz.
The cost in the number of choices is $O_h(n^{(|S|+|T|-2r)/2})$.
Sum over common sets by Cauchy–Schwarz again. Each squared
coefficient is counted at most $2^h$ times.

Apply (3) to each term of $P^2$. A singleton $Z_i$ has
independent absolute mean at most $2\sqrt q$, and a repeated
coordinate has second moment one. Thus the transfer error
is $O(L m^h/\sqrt p)=o(1)$ by (6) and $h\beta<1/2$.

For $G$ the fixed words give a new array
$u_S=\sum_{J\subseteq R}g_{S\cup J}\prod_{i\in J}V_i$
on the remaining labels. Since $|V_i|\ll q^{-1/2}$,
Cauchy–Schwarz and (5) give
$\sum_{S\supseteq I}u_S^2\ll q^{|I|}$ for all $I$.
In the fourth power, terms with any singleton are negligible
even after summation, by the active-pole estimate above.
For the others, (3) and
$\mathbb E_0|V_i|^t\ll q^{1-t/2}$ for $2\le t\le4$
bound their absolute contribution by a constant times
$$
                       \mathbb E_0\left(\sum_S |u_S| Z_S\right)^4.
$$
Indeed $\mathbb E_0 Z_i^t\gg q^{1-t/2}$ for $t=2,3,4$ and
small $q$, including the odd moment.

To bound this last expression, replace $Z_i$ by $Z_i-Z'_i$
with independent copies. Jensen and multilinearity give an
upper bound. These independent symmetric variables admit
independent fair signs conditional on their magnitudes.
Apply the [degree bound for sign polynomials](paley-pole-marginals.md#two-poles-control-different-halves-of-the-score)
to the fourth moment. After averaging the magnitudes we obtain
$$
 \ll_h \sum_{S,T}u_S^2 u_T^2 q^{-|S\cap T|}
 \le \sum_I q^{-|I|}\left(\sum_{S\supseteq I} u_S^2\right)^2
 \ll_h1 .
$$
In the last step apply the coefficient bound to one factor
and count subsets of each $S$ in the other.

The independent absolute mean of $q^{-|R|/2} Z_R$ is
$(2\sqrt{1-q})^{|R|}$, bounded also in the pole model by
(3). Conditioning on $R$ in each term (4) and using Hölder
therefore gives, for $A=1$ or $G$ and any random variable $J$,
$$
 \mathbb E |F|G^2\ll1,\qquad
 \mathbb E |FAJ|\ll\sup_{R,\omega}\|J\|_{4\mid R=\omega}.             \tag{7}
$$
Here the supremum fixes at most $h$ words. With $A=1$ one
can use the conditional second norm. The same bounds hold
with $\mathbb E_0$. The convex representation of $F$ has
total weight one, so no factor for the dimension is lost.

## Comparing the two counts at moderate deviations

Let $H$ be the pair of normalized sums defining $T$, replacing
$Z_i$ by $V_i$. For some constants $\kappa,\nu>0$, we claim
that uniformly for $\|u\|\le\kappa\sqrt L$ and $A\in\{1,G\}$,
$$
    |\mathbb E FA e^{\mathrm i u\cdot T}
          -\mathbb E_0 FA e^{\mathrm i u\cdot T}|\ll p^{-\nu}.       \tag{8}
$$

**The change of coordinates.** After fixing any $h$ words,
$\mathbb E\|T-H\|^2$ and the independent counterpart are
power-small. The fixed terms have squared size $O(1/\lambda)$.
A single remaining label contributes a mean square of
$O(\rho^{-1}-1)$ by (3). For two distinct labels the terms
with at least one $V$ are negligible by the active-pole
estimate. The product of the two $Z$ terms has expectation
$O(Lq/\sqrt p)$ by (3) and centering. After normalization
this costs $O(L\lambda/\sqrt p)$. Thus (7) allows the change
between $T$ and $H$ with a power error, using
$|e^{\mathrm i x}-e^{\mathrm i y}|\le\min(2,|x-y|)$.

**Conditional characteristic functions.** Fix any $2h$ or
fewer words and omit them from the sums in $H$. We can restore
them as a common phase. Consider a real unit projection $W$
of the remaining sums. Take $D$ the largest even integer
below $\epsilon L$ for a sufficiently small fixed $\epsilon>0$.
For $1\le j\le D$, terms of $W^j$ with a singleton contribute
in total at most
$$
       (C\sqrt{n/q})^j
       \left(\frac{C_h(j+1)}{\sqrt p}\right)^{l_0}
                          \le \exp(-c_1 L^2)
$$
for some $c_1>0$ when $\epsilon$ is small enough, since
$l_0\gg_\eta L$. They have zero independent expectation.

For terms without singletons, group the $j$ indices into
$l\le j/2$ distinct labels. There are at most $2^j j^{j-l}$
partitions, by choosing the first occurrence of each label
and assigning the other positions to these representatives.
The independent absolute moment for a label of multiplicity
$t\ge2$ is at most $C^t q^{1-t/2}$. Thus the total independent
absolute contribution is bounded by
$$
          C^j\sum_{l\le j/2} j^{j-l}\lambda^{l-j/2}
                       \le (C'\sqrt j)^j
$$
since $j/\lambda=o(1)$. By (3) the error on these terms is
at most $p^{-1/2+O(\epsilon)+o(1)}(C'\sqrt j)^j$.
In particular both even moments at $D$ are bounded by
$(C''\sqrt D)^D$.

Taylor expansion of $e^{\mathrm i v W}$ through order $D-1$
has expected remainder at most
$(C'''|v|/\sqrt D)^D$. Choose $\kappa$ small enough that
this is at most $p^{-2}$ for $|v|\le\kappa\sqrt L$.
The errors for the lower terms sum to at most
$p^{-1/2+O(\epsilon+\kappa^2)+o(1)}$. Here
$\sum_{j\ge1}(C'\sqrt j)^j |v|^j/j!\ll\exp(O(v^2))$
by Stirling and Cauchy–Schwarz. This proves the conditional
comparison for $H$ without $FA$.

**Restoring the score.** Condition on $R$ in (4). Expand
the remaining $P$ and $A$ in their respective $Z$ and $V$
coordinates. In each product term condition additionally
on the words it uses. The total number fixed is at most
$|R|+(h-|R|)+h=2h$. Compare the conditional characteristic
functions just proved, and compare the probabilities of
the additional words by (3). A term indexed by $S,T'$ costs
its independent absolute moment, at most
$O_h(p^{h\xi}q^{|S\triangle T'|/2})$ by Cauchy–Schwarz on
shared coordinates and the absolute first moment bounds
for the others. Thus (6) costs $O(p^{h\xi}m^h)$. The
outer factor in (4) has bounded absolute mean and its
word probabilities also satisfy (3). Since $h(\beta+\xi)<1/2$,
choosing $\epsilon$, then $\kappa$, sufficiently small
leaves a power saving. This proves (8).

## A positive score above both expected sizes

Call an outcome bad if some poles repeat or some inverted
eligible grid fails admissibility. Even after fixing the
words at any $h$ labels, its probability is
$$
                 O_h(b^2/p+b(1+\lambda)^4/\sqrt p).                 \tag{9}
$$
Indeed, the conditional poles are still independent, each
with point probabilities $O_h(1/p)$. For a potential conflict
of two distinct edges, suppose $l\le4$ additional labels
must be eligible. This has probability $O_h(q^l)$ by (3).
Condition on these additional words as well, still using
at most $h+4\le 2h$ fixed words since $d\ge2$. The
[square-cover conflict count](paley-square-cover.md#getting-the-three-maximal-cardinalities)
excludes $O(\sqrt p)$ values of any one pole. Indeed the
two balanced progressions $S,T$ satisfy
$|(S/S)\cup(T/T)|\le 2|S|+2|T|$, since each ratio uses
an exponent difference. For two distinct edges the ratio of
their inverted differences is a nonconstant rational function
of degree at most two, because the unordered endpoint pairs
differ. Each forbidden ratio therefore excludes at most two
pole values. This includes equality of two differences. Sum over $O_h(n^l)$ choices,
over $l$ and over the poles. Bound (9) saves a power since
$\beta<1/8$.

Fix a small constant $a>0$, to be chosen below. Put
$z=(2a\sqrt L,2a\sqrt L)$ and
$\Phi(t)=\exp(-32\|t-z\|^2)$. For any polynomial $R$ in
two variables of degree at most $2h$ with Euclidean coefficient
norm at most one, (8) implies
$$
       |\mathbb E FA R(T)\Phi(T)-\mathbb E_0 FA R(T)\Phi(T)|
                    \ll p^{-\nu'}                                  \tag{10}
$$
for some $\nu'>0$ uniform for $0<a\le1$. To see this, translate
the polynomial by $z$. Its coefficients grow by at most
$O_h((1+L)^h)$. The Fourier transform of each monomial times
the fixed Gaussian is a polynomial times a Gaussian, by
differentiating the Gaussian transform. In Fourier inversion,
use (8) inside radius $\kappa\sqrt L$ and (7) outside. The
tail is exponentially small in $L$, absorbing the logarithmic
loss.

Suppose that on all good outcomes with both $T_i\ge a\sqrt L$
the score is nonpositive. Outside this quadrant $\Phi\le p^{-32a^2}$.
The bad outcomes have power-small contribution to
$\mathbb E |F|$ by (7) and (9). Apply (10) for $A=R=1$,
using $\mathbb E_0[F\mid T]=0$. Since $|F|=2F_+-F$ we get
$$
                \mathbb E|F|\Phi(T)\ll p^{-\nu''}+p^{-32a^2}
$$
for some $\nu''>0$ independent of $a$. Thus by Cauchy–Schwarz,
(7) and the bound on $\sup_t |R(t)|\sqrt{\Phi(t)}$,
$$
       |\mathbb E F G R(T)\Phi(T)|
               \ll_h (1+L)^h(p^{-\nu''/2}+p^{-16a^2}).               \tag{11}
$$

In the independent model,
$Q(T)=\mathbb E_0[FG\mid T]$ is a polynomial of degree at
most $2h$. Indeed, first condition on every $w_i$, which
replaces each $V_i$ in $G$ by $Z_i$. Reduce repeated indicator
powers and use the falling-factorial inclusion probabilities
conditional on the two counts. We have $\mathbb E_0 Q=1$.
The Euclidean norm $M$ of its coefficients is bounded below
by a positive constant, since all fixed independent moments
of $T$ are bounded. This also follows by the no-singleton
count above with $Z$ in place of $V$.

Take $R=Q/M$. Then
$$
      \mathbb E_0 FG R(T)\Phi(T)=M\mathbb E_0 R(T)^2\Phi(T)
                                  \ge p^{-4a^2-o(1)}.                \tag{12}
$$
For details, on the unit square $z+[0,1]^2$, the independent
coordinates come from two binomials of mean $\lambda$,
with lattice spacing $\Delta=(\lambda(1-q))^{-1/2}$.
Each lattice point has mass at least
$\Delta^2p^{-4a^2-o(1)}$ by Stirling. In one dimension
the logarithmic mass after division by $\Delta$ is
$-t^2/2+O(1+(1+|t|^3)/\sqrt\lambda)$ throughout this range,
by expanding the binomial relative entropy at $q$.
Translation by $z$ and its inverse have coefficient norm
cost at most $O_h((1+L)^h)$. The matrix of the inner products
of monomials on the translated grid, with weight $\Delta^2$
per point, converges to the positive definite matrix for
Lebesgue measure on $[0,1]^2$ after moving the grid back to
that square. Hence the sum of $R^2$ there with weight
$\Delta^2$ loses at most a power of $1+L$. The Gaussian is
bounded below on this square. This proves (12).

Choose $a$ so small that $4a^2<\min(\nu',\nu''/2)$.
Then (10) contradicts (11) and (12). There is a good
positive-score outcome with both counts at least
$\lambda+a\sqrt{\lambda(1-q)L}$. Taking $c<a/3$ in (1)
makes this at least $m$. All power estimates above were
uniform for $m/2\le\lambda\le2m$. This order of choices
therefore incurs no dependence on the score or the parents.

Thin independently to $m$ on each side. Injectivity and
edge signs persist on subsets. Every $d$-by-$d$
block present before thinning survives with the same positive
conditional probability, so there is a valid thinned outcome
of positive score. Finite convex separation gives (2) at
$i=j=d$ because every outcome has the same number of blocks,
$\binom md^2$, so a strict separator from the desired constant
vector could be centered by subtracting its mean coefficient.
Sum over extensions to get each smaller marginal. Discard the
extra poles. This finishes the written proof.

## A reduction for arbitrary parents

For any prescribed real array $a_{xy}$, every moment of
order at most $d$ of its average on the selected $U\times V$
is exactly the corresponding moment under **independent uniform
$m$-subsets**. Expand the power and use (2), including terms
with repeated vertices. More generally all products using
at most $d$ distinct labels per side have the same inclusion
probabilities. Taking $d=2$ gives the hypotheses of the
[finite bias increment](paley-pole-marginals.md#the-exact-bias-gain)
for the Paley matrix.

This reduces the original unweighted problem to a smaller class
of ordinary rectangles. Fix $0<\epsilon\le1$ and choose
$0<\beta<\min(1/8,\epsilon)$. Given arbitrary parents of
sizes at least $p^\epsilon$, first take disjoint $n$-sets
with $n=\lfloor p^\epsilon/4\rfloor$ by the
[weighted disjoint selection](paley-square-cover.md#getting-the-three-maximal-cardinalities).
This preserves or increases the original absolute mean.
Take $d=2$ and $k=\lfloor\log_2(n/m)\rfloor$ above. By (2)
some outcome has at least the oriented mean of these $n$-sets.
Thus it would suffice to prove a power saving just on
$m$-by-$m$ rectangles with $k$ sign-preserving inversions,
all admissible for the same prescribed square cover. This
last condition has an arithmetic content even if the original
sets had repeated differences.

The [higher-order obstruction](paley-sign-cell-limit.md) rules
out arbitrary increases in $d$ for fixed $\beta$ even at the
mean cell size and without requiring admissibility.

No step makes the four-cycle signs on the original sets
independent. In every chart each four-cycle sign is
unchanged and its sampling probability is exactly the usual
one. This proves a selection theorem, leaving the upper
bound on the original arithmetic moment open. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCellMoments.lean)
checks the pattern and moment transfer given the inclusion
masses, even for walks that repeat labels. The construction
of the distribution and the analytic estimates here are written
arguments.

## An exact finite check

The [probe](../../../scripts/probes/probe_paley_sign_cells.py)
uses six consecutive rows and six consecutive columns, choosing
three per side. Partition each side into pairs. Let $t(U)$
vanish unless $U$ picks exactly one label in each pair, in
which case it is the product of the three choice signs.
Give $(U,V)$ mass $(1+t(U)t(V))/400$. For any prescription of
at most two labels on a side there is an untouched pair.
Switching the choice in that pair cancels the signed correction.

At each prime the probe checks all 484 joint inclusion events
and finds two distinct sign-preserving poles with admissible
images for every one of the 368 positive-mass outcomes.
The table gives the difference from the uniform raw moments
of the nine-entry **sum**, multiplied by 400.

| Prime | Order zero | Order one | Order two | Order three |
| --- | ---: | ---: | ---: | ---: |
| 65537 | 0 | 0 | 0 | -144 |
| 65539 | 0 | 0 | 0 | 240 |

Thus two-by-two inclusion probabilities alone do not force
agreement at the next order, even with two admissible charts.
The computation checks specific instances and is independent
of the asymptotic existence argument.
