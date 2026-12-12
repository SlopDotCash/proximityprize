# A whole-kernel obstruction to slicing discounted jets

The two [discounted interpolation profiles](discounted-jets.md) give
nonzero equations at $A=549453955$ agreements on every received word.
On **one word on the actual sponsor grid**, every such equation must
use the high derivative slots, even after arbitrary linear combinations.

Take $n=2^{30}$, $D=2^{29}-1$, and $F=\mathbb F_p$ for any prime
with $n\mid p-1$. This includes the BLS scalar field and every
qualifying larger sponsor prime. Work on $\mu_n$, or scale the input
to any multiplicative coset. For slots $Y_0,\ldots,Y_r$ use
$$
 \Delta(Q)=\max_{X^xY^\alpha\in\operatorname{supp} Q}
     \left(x+\sum_i(D-i)\alpha_i\right).
$$
The contact kernel at cutoff $a_*$ and positive integer $m$ consists of
all polynomials of $\Delta<m a_*$ whose substitution
$$
 X=a+T,\quad Y_0=y_a+TU_0,\quad Y_i=U_{i-1}+TU_i\quad(1\le i\le r)
$$
is divisible by $T^m$ at **every** site with all $U_i$ free.
There is no further support restriction. For the coset $b\mu_n$,
transport messages by $f(X/b)$ and received values by $y'_{ba}=y_a$.
The chart scales by $T'=bT$, $U'_i=b^{-i-1}U_i$, $Y'_i=b^{-i}Y_i$,
preserving orders and degrees.

For a suitable phase of the word below this kernel is zero for
$r\le32$ even at $a_*=551947501$. At $a_*=A$ and $32<r\le4388275$
the entire kernel vanishes on the jets of a 32-dimensional space
of messages. At higher orders the following table gives lower bounds
on total degree in $Y_{33},\ldots,Y_s$ for every nonzero kernel member
at the two positive profiles.

| Highest slot $s$ | $m$ | Suitable phase | Explicit phase 1 |
|---:|---:|---:|---:|
| 524,200,000 | 1,790,800,000,000,000 | 8,280,430,227,465 | 6,971,877,779,116 |
| 529,000,000 | 1,829,200,000,000,000 | 8,383,368,126,903 | 7,058,502,737,146 |

## The word and the list inside the component

Set $h=n/64$, $B=D+2h=570425343$ and take a primitive 64th root
$\zeta$. Use a [fixed-product quotient](new-quotient.md). Choose
all 33-subsets $T$ of the nonzero exponents modulo 64 summing to
$\sigma$. Their locators $L_T(Z)=\prod_{j\in T}(Z-\zeta^j)$ are
monic with the same nonzero constant. Fix one such locator $R$.
Let $H$ be monic of degree $h-1$ vanishing at all but one site over
$x^h=1$. Use
$$
 y_x=H(x)R(x^h)/x^h,\qquad
 f_T(X)=H(X)(R(X^h)-L_T(X^h))/X^h .
$$
The quotient in $X^h$ has degree at most 31. Each message agrees
at exactly $33h+h-1=B$ sites and lies in
$V=H(X)F[X^h]_{\le31}$ of dimension 32.

The affine map from monic degree-33 locators with that constant to
$V$ is bijective. A locator with $b$ distinct usable roots has
$bh+h-1$ agreements plus at most one at the remaining site above 1.
Since $32h<A\le33h-1$, exactly those with $b\ge32$ qualify. Each
32-subset determines one locator, since the constant fixes the
remaining root, possibly repeated. Locators with 33 usable roots
are counted 33 times. Thus with $N_\sigma$ the number of chosen
33-subsets,
$$
 |V\cap\mathcal L_A|=\binom{63}{32}-32N_\sigma<2^{59}.
$$
The verifier counts all phases. Phase 1 gives 485,923,067,523,901,635
qualifying messages inside $V$. In particular $V$ contains extraneous
solutions, and this restricted list is far below the BLS budget.
This count says nothing about list members outside $V$.

## A uniform multiplicity bound on the locators

For some $\sigma$, every nonzero polynomial $P$ on the 32 free
coefficients, even over any extension field, satisfies
$$
 \mathbb E_{T\mid\sigma}\operatorname{mult}_{L_T}P\le u\deg P,
 \qquad u=0.53564.                                             \tag{1}
$$
Here multiplicity is the least total degree after translating to the
point. For phase 1 one can take $u=0.5475$.

Expose the chosen roots in uniform random order. With $b$ still to
choose, divide out the exposed factors. This leaves a monic polynomial
of degree $b$ with prescribed nonzero constant and $b-1$ free
coefficients. Let $p_x$ be the conditional probability that available
exponent $x$ is included, given the prefix and phase. For $b\ge3$
the hyperplanes imposing individual roots are distinct, since the
first two variable coefficients in evaluation have ratio $\zeta^x$.
Remove from $P$ all such linear factors with multiplicities. Each
degree removed costs at most $\max_x p_x$ in expected multiplicity.
The residual restricts nontrivially to each hyperplane, with degree
no larger and multiplicity at the point no smaller. Dividing out
the exposed locator factor parametrizes that hyperplane by the next
coefficient space via an affine isomorphism. For $b=2$ the possible
pairs of a fixed sum are disjoint and give distinct points of a line.
The univariate multiplicity bound then costs at most $\max_x p_x$
per degree. Inductively the multiplier for any $P$ is at most
$\mathbb E[\max_{2\le b\le33}\max_x p_x\mid\sigma]$. Indeed the
expected maximum bounds both the current cost and the conditional
average of the continuation costs.

To average this last bound, first omit a uniformly random exponent
and then choose a uniform 33-subset from the others. Translating the
omitted exponent to zero merely relabels the conditional problem,
shifting the initial sum accordingly. Before translation, the
available set $W$ is uniform of size $M=b+30$, and the remaining
$b$-subset is uniform in $W$. Put $C=\binom Mb$. For sum $z$ write
$D_z$ for the number of such subsets and $N_{x,z}$ for the number
containing $x$. The actual sum has conditional probability $D_z/C$.
Thus in averaging $(\max_x p_x-c)_+$ the denominator $D_z$ cancels
and we can bound the maximum by a sum of positive parts.

Set $c=33/63+10^{-7}$, $g=c-b/M>0$. For uniform $W$, uniform
$x\in W$ and independently uniform $z$ modulo 64, let
$Z=(N_{x,z}-cD_z)/C$. Its mean is $-g/64$. Applying
$v_+\le(v+a)^2/(4a)$ with $a=g/64$ gives
$$
 \mathbb E(\max_x p_x-c)_+\le64M\,\mathbb E Z_+
 \le \frac{M64^2}{4g}\operatorname{Var}Z .
$$
For $e_i$ the equal-sum probability for ordered disjoint $i$-sets
in the full group,
$$
 \operatorname{Var}Z=
 \frac1{64}\sum_{i=0}^{\min(b,30)}
 \frac{\binom bi\binom{30}i}{C}e_i
 \left(\frac{b-i}{M}-2c\frac bM+c^2\right)-(g/64)^2 .
$$
Indeed two independent subsets of $W$ intersect in $b-i$ elements
with the displayed hypergeometric probability. Their differences
are uniform disjoint $i$-sets, and $x$ lies in both with conditional
probability $(b-i)/M$. The verifier counts subsets by size and sum,
squares and sums their populations, then removes intersections.
Each disjoint equal-sum pair of size $j<i$ extends to an ordered pair
of size $i$ in $\binom{64-2j}{i-j}$ ways by adding a common set.

At $b=2$ excess occurs only for a unique pair of its sum. The
involution $x\mapsto z-x$ has $f=0$ or $2$ fixed points for 32 sums
each. With $t=(64-f)/2$ two-cycles, choose one complete pair, $i$
fixed points and one element from each of $30-i$ other pairs. This
gives $t\sum_{i=0}^f\binom fi\binom{t-1}{30-i}2^{30-i}$ choices per
sum, out of $\binom{64}{32}\binom{32}2$ possible marked sets and pairs.

Adding the bounds for $b\ge3$ and $(1-c)$ times this last probability
gives a total excess $E$ with $c+E\le0.535639655501$. This bounds the
average of the flag maxima, hence a single phase works for every
polynomial in (1). Odd units act transitively on odd phases while
fixing the omitted zero. Their conditional bound is at most
$c+E/\Pr(\sigma\text{ odd})<0.5475$.

## From contact to common vanishing

Write $K=F(X)$ and use Hasse jets $j_rf$. For $r<D$ and
$D<a_*<B$, a nonzero kernel member vanishes at each $j_rf_T$ as a
polynomial in the jet variables over $K$ to multiplicity at least
$$
 \ell=1+\left\lfloor m(B-a_*)/(B-D+r)\right\rfloor.             \tag{2}
$$
At a hit, specialize $U_i$ to the $i$th Hasse derivative of
$(f_T(X)-f_T(a))/(X-a)$ evaluated at $a+T$. This realizes the jet.
Translate these $U_i$ by free increments. At fixed increment degree
$j<\ell$ descend on the index sum of the desired Hasse partial.
Its coefficient contains $T^j$ times that partial and all other terms
use higher index sums, since an increment of $U_i$
can enter through $Y_i$ with factor $T$ or through $Y_{i+1}$
with factor one when $i<r$. Those partials have
already vanished identically. Thus the partial has total root order
at least $(m-j)B$, while its degree is less than
$m a_*-j(D-r)\le(m-j)B$. This proves (2) for arbitrary $m$ without
factorial division.

The first 32 jet rows on $HX^{jh}$, $0\le j<32$, are invertible
over $K$. Multiplication by $H$ acts triangularly with diagonal $H$,
and after removing powers of $X$ the remaining matrix is
$\binom{jh}{i}$, invertible by Vandermonde since $p>n$. Thus the
$K$-linear jet image $V_r$ fills the space for $r\le31$ and has
dimension 32 thereafter. The same proof on a scaled grid uses
$H$ and the scaled powers, with identical rank.

In linear coordinates adapted to $V_r$ let $e$ be the minimum
degree in the normal variables. A nonzero coefficient of normal
degree $e$ has degree at most $\deg_Y Q-e$ on $V_r$. Pulling it
back to locator coordinates preserves nonzeroness by surjectivity.
Its multiplicity on each configuration point is at least $\ell-e$.
By (1), (2) and $\deg_Y Q<m a_* /(D-r)$,
$$
 \frac em>\frac{1}{1-u}
 \left(\frac{B-a_*}{B-D+r}-u\frac{a_*}{D-r}\right).            \tag{3}
$$
For $a_*=A$ the right side is positive through $r=4388275$
($3619920$ for phase 1). Positive $e$ is impossible in the full
ambient space. In higher codimension it forces every equation to
vanish on all of $V_r$ throughout this range.

## Removing the last factor and slicing

At $r=32$ the image is a hyperplane. Take its primitive homogeneous
linear equation $L=\sum_i p_i(X)Y_i$, with $S=p_{32}\ne0$ by the
first 32 rows. Write $Q=L^e Q_0$ removing the entire power over $K$.
Primitivity gives a polynomial quotient by Gauss's lemma. Discounted
degrees add, as do forward orders $g_a$ since the chart is invertible
over $F(T)$.

The last free variable gives $g_a(L)\le\operatorname{ord}_a S+1$.
In case of equality the coefficients of the other free variables give
$p_{i+1}(a+T)\equiv-Tp_i(a+T)\pmod{T^{g_a(L)}}$. Thus all $p_i(a)$
for $i>0$ vanish and primitivity forces $p_0(a)\ne0$. Every solution
in $V$ then vanishes at $a$, so $H(a)=0$. On each set of $B$ hits,
$$
 \sum_a g_a(L)\le\deg S+h-1\le\Delta(L)-D+32+h-1<\Delta(L).
$$
This is the [contact division](contact-division.md) allowance for
this linear equation. In the descent for $Q_0$ the partial has total
root order at least $(m-j)B-e\sum_a g_a(L)$, allowing negative
individual lower bounds. Its degree is strictly below
$m a_*-j(D-32)-e\Delta(L)$. Hence (2) still holds for $Q_0$.
It restricts nontrivially to the hyperplane, contradicting (3) with
normal degree zero whenever
$$
 a_*\le\lambda=\left\lfloor
 \frac{B(D-32)}{D-32+u(B-D+32)}\right\rfloor.
$$
This proves the zero-kernel assertion through order 32, since lower
orders embed into order 32. The cutoffs are 551947501 and 551551907
respectively.

Finally take $32<s<D$ and $a_*=A$. Select a nonzero coefficient
$P_\alpha$ of maximal total tail degree $t$ in $Y_{33},\ldots,Y_s$,
breaking ties by maximal weight $w=\sum_{i>32}i\alpha_i$. After
substitution the coefficient of the matching tail monomial in the
free variables is exactly $T^t$ times the low-order chart of
$P_\alpha$. Any other source would have to retain tail degree while
lowering an index, hence have strictly higher original weight.
For $t<m$ the coefficient has contact at least $m-t$ and
$$
 (m-t)\lambda\le\Delta(P_\alpha)<mA-Dt+w\le mA-(D-s)t.
$$
Consequently $t>(\lambda-A)m/(\lambda-D+s)$, also automatic for
$t\ge m$. Projection onto coefficients at or above the resulting
integer lower bound is injective on the whole kernel. This excludes
canceling the high degrees by taking more equations. It leaves open
elimination methods that give up simultaneous contact, and does not
resolve the sponsor list bound.

Run the [exact verifier](../../../scripts/probes/kernel_slicing.py)
with assertions enabled.

    python3 -B scripts/probes/kernel_slicing.py
