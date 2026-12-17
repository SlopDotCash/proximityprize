# Comparing different products with two external labels

## The result

Take any prime $p$ at least the BLS scalar prime with $256\mid p-1$
and the [scalar palette problem](list-structure.md#5-the-remaining-mathematical-question).
There are 254 data labels $S$ in $\mu_{256}$ and a prediction at
a missing label must use one of at most $2^{22}$ values. Take
$M\ge B=154095187621958656428822154526901524485$ distinct messages
of degree at most 31, each agreeing with an arbitrary word $w$
on a marked 33-set $T$. No common product is assumed.

**Theorem.** The [exterior exchange graphs](list-exchange-cycles.md)
have **more than 1043 ordinary labelled exchanges per message on
average**. An exchange deletes a nonantipodal pair $Q$ from $T$
and gains a pair $E$ outside $T$, with $\prod E\ne\prod Q$,
giving the marked selector of another message. Both directions are
counted. Consequently the multigraphs have more than 291 independent
cycles of length at most six on average in their binary cycle spaces.
In particular the list cannot split into pieces of fixed product
with no exchanges between the pieces.

The earlier argument gave a stronger bound at BLS using a
short-relation certificate for chords. Here the only locators
needing arithmetic transfer have **at most three roots**. This
matters because the [pair and triple transfer](list-ratio-height.md)
works at all the primes above. The conclusion concerns the graph.
The short cycles need not impose independent equations, and we have
no general lifting theorem for those cycle equations.

### Why two labels?

Fix a message $f$ and write $L_T(Y)=\prod_{x\in T}(Y-x)$.
Partition the exterior labels with nonzero error into levels of
$$
 U_T(x)=x(w(x)-f(x))/L_T(x).
$$
Write $\ell_i$ for the sizes and $N_T=\sum_i\binom{\ell_i}2$.
Two new roots of the same product as the old roots must belong
to a single level. Each level of value $\lambda$ gives its own
formula $V=f+\lambda L_T/Y$ with support $S_V$ of size
$m=33+\ell_i$. It agrees with $w$ exactly on $T$ and the level.
Different messages can give the same formula, which is a Laurent
polynomial with powers from $-1$ through 32 and both extreme
coefficients nonzero.

With [one common product](list-product-samples.md), a carefully
chosen 33-set can identify the formula. With varying products we
have to use 34 sites for uniqueness. The extra site is expensive.
But if there are two substantial levels, a pair of sites from one
of them imposes an additional constraint on the other. In fact,
for $x,y$ in a level different from that of $V$,
$$
 \frac{L_T(x)}{L_T(y)}=\frac{x(w(x)-V(x))}{y(w(y)-V(y))}. \tag{1}
$$
Both sides are defined and nonzero. The right side is known from
$V,x,y$ even if the marked selector is unknown.

The central issue is how many subsets of a 34-set can give one
prescribed ratio. The target ratio and the number of roots chosen
can depend on the sample. We will average a quantity bounding
**every** such choice at once. This is the new step which replaces
the short-relation certificate.

## 1. From a coefficient to a mean chord

Fix distinct $x,y$ on the full grid with $y\ne-x$. For each of
the $n=254$ remaining labels put $r_z=(x-z)/(y-z)$. Use a uniform
multiplicative character $\chi$ of the prime field and an independent
uniform angle $\theta$ in $[0,2\pi]$. For a 34-set $J$ from those
labels put
$$
 K(J)=\mathbb E_{\chi,\theta}\prod_{z\in J}
           |1+e^{i\theta}\chi(r_z)|.
$$
For every $j$ and every target in the multiplicative group,
the number of $j$-subsets of $J$ with that product of $r_z$ is
at most $K(J)$. Indeed multiply the factors without absolute values,
insert the conjugate character at the target and the phase
$e^{-ij\theta}$, then average. Orthogonality recovers the count.
The triangle inequality gives the bound.

For uniform $J$, averaging a product without replacement gives
$$
 \mathbb E_J K(J)\le \mathbb E_{\chi,\theta} Y^{34},
 \qquad
 Y=\frac1n\sum_z |1+e^{i\theta}\chi(r_z)|.
$$
For a proof of the product inequality, let $a_i$ be the nonnegative
factors, $e_j$ the elementary symmetric sums and $b_i$ the sum of
order $j-1$ omitting $i$. For $j\ge2$, $b_i-b_l$ equals $a_l-a_i$
times the nonnegative sum of order $j-2$ omitting both. Thus
$n\sum_i a_i b_i\le(\sum a_i)(\sum b_i)$ by summing the difference
products. Since $\sum a_i b_i=j e_j$ and $\sum b_i=(n-j+1)e_{j-1}$,
iteration proves the claim.

We prove $\mathbb E Y^{34}<14000$. A direct expansion into
moments through order 34 would require more arithmetic than we
have. The following bound only needs moments through order six.

## 2. Six moments from three roots

Let $\mu_\chi=n^{-1}\sum_z\chi(r_z)$. The $r_z$ are distinct, so
$e_2=\mathbb E|\mu_\chi|^2=1/n$. Use the following upper bounds
on the fourth and sixth moments,
$$
 e_4=0.0000521,\qquad e_6=0.00000116.
$$
To see them, for $j=2,3$ write $D_j$ for the number of ordered
pairs of $j$-subsets with equal ratio product. The
[enumeration](../../../scripts/probes/probe_list_triple_ratios.cpp)
gives $D_2\le49000$ and $D_3\le7031500$. Rotate and choose the
generator so the exponents of the two anchors are zero and one of
$1,2,4,8,16,32,64$. By the transfer theorem all coincidences
survive reduction at the auxiliary prime 998244353. The enumeration
sorts all the products and sums squared multiplicities, including
the triples containing a pair of product $xy$.

Write $P_j=\sum_z\chi(r_z)^j$. Its norm in $L^2(\chi)$ is at most
$\sqrt{jn}$ since a $j$th power has at most $j$ preimages.
The symmetric sums of orders two and three in the character
values have norms $\sqrt{D_2},\sqrt{D_3}$ by orthogonality.
Using $P_1^2=2e_{2,\chi}+P_2$ and
$P_1^3=6e_{3,\chi}+3P_1P_2-2P_3$, where $e_{j,\chi}$ denotes
these symmetric sums, gives
$$
 \begin{aligned}
 \|P_1^2\|_2 &\le2\sqrt{49000}+\sqrt{2n}\le n^2\sqrt{e_4},\\
 \|P_1^3\|_2 &\le6\sqrt{7031500}
       +3n^2\,2^{1/4}\sqrt{e_4}+2\sqrt{3n}
       \le n^3\sqrt{e_6}.
 \end{aligned}
$$
For the middle term use Cauchy on the fourth moments and the
fact that $\chi^2$ has density at most twice uniform. More
generally $\chi^i$ has density at most $|i|$ times uniform for
$i\ne0$. For the odd moments use $e_3=\sqrt{e_2e_4}$ and
$e_5=\sqrt{e_4e_6}$ as upper bounds.

## 3. How a sixth moment controls the 34th

Split the possible mean chords at $T_0=1.61$. Put
$X=\operatorname{Re}(e^{i\theta}\mu_\chi)$. Cauchy gives
$Y^2\le2+2X$. Thus $Y>T_0$ implies $X>0.29605$, where
$$
 ((1+X)/2)^{17}\le X^6.
$$
Indeed the affine function $(1+X)/2$ lies below the concave
function $X^{6/17}$ at both endpoints of $[0.29605,1]$. Hence on
this event we may use $2^{34}X_+^6$. Its unconditional mean is
at most $2^{34}(5/32)e_6$, since the positive half of the sixth
cosine moment contributes $5/32$.

On the rest of the interval we need a good approximation near
the usual mean. Take an even polynomial $P(t)=\sum_{j=0}^{11}p_jt^{2j}$
matching $2t$ in value and derivative at
$$
 t\in\{9914,9239,7934,6088,3827,1305\}/10000.
$$
These nodes were chosen near cosines spaced uniformly in angle.
The [replay](../../../scripts/probes/probe_list_ratio_samples.py)
solves the rational system and divides $P(t)-2t$ by the squares
of all six linear factors. The remainder at each division is
zero and the last quotient has nonnegative coefficients. Therefore
$P(t)\ge2t$ on the entire positive half-line.

Apply this to $t=|\cos(\phi/2)|$ and use
$|1+e^{i\phi}|=2t$. The constant and exponential coefficients are
$$
 a=\sum_j p_j\binom{2j}j4^{-j},\quad
 c_i=\sum_{j\ge i}p_j\binom{2j}{j-i}4^{-j},\quad c_{-i}=c_i.
$$
Consequently
$$
 Y\le a+Z,\qquad
 Z=\sum_{0<|j|\le11} c_j e^{\mathrm i j\theta}\mu_{\chi^j},
$$
where the exponential denotes frequency $j$. This real variable
has mean zero. For $2\le k\le6$,
$$
 |\mathbb E Z^k|\le
 B_k=e_k [z^0]\left(\sum_{0<|i|\le11}|c_i|\,|i|^{1/k}z^i\right)^k.
$$
The constant coefficient accounts for integration in angle.
For its surviving terms apply Hölder in $\chi$ with all exponents
$k$, using the density bound on each power. Taking absolute values
only after angle averaging is important.

For $Y\le T_0$ use the following polynomial in $Z$,
$$
 R(Z)=\sum_{j=0}^5\binom{34}j a^{34-j}Z^j+
 Z^6\sum_{j=6}^{34}\binom{34}j a^{34-j}(T_0-a)^{j-6}.
$$
It majorizes $Y^{34}$. If $a+Z\le T_0$, the Taylor remainder of
$(a+Z)^{34}$ after order five divided by $Z^6$ increases with $Z$
on $Z\ge-a$, by the integral form with nondecreasing sixth
derivative. This includes negative $Z$. If $a+Z>T_0$, the
polynomial is increasing there and its boundary value is
$T_0^{34}$. Also $R(Z)$ is nonnegative on the high event, where
$Z>0$. Thus we can average $R(Z)+2^{34}X_+^6$ unconditionally.
The rational upper bounds for the low powers, remainder and
high event respectively are 8715, 1980 and 3114. Their sum is
less than 14000. This proves the sample bound.

## 4. Comparing the levels seen by one message

For an integer $l\ge1$ define
$$
 h(l)=\frac l{34}\binom{34}{\min(l,17)},\qquad
 e(l)=\binom l2-\lfloor l/2\rfloor .
$$
The second counts a lower bound for nonantipodal pairs. We claim
$$
 \mathbb E_T\sum_i h(\ell_i)\sum_{j\ne i}e(\ell_j)
 \le C=14000\binom{254}2\binom{254}{34}/B. \tag{2}
$$

Fix the formula $V$ from one level, of support size $m=33+l$.
Take a nonantipodal pair $x,y$ in another level. They must be
outside $S_V$. For the selectors obeying (1) count markings
by a 34-set $J$ in $S_V$ omitting exactly $d=\min(l,17)$ of
its own sites from the selector. Each selector has
$\binom{33}{34-d}\binom ld$ markings. For each $J$ we can first
choose the $d-1$ selector sites outside $J$ and then use (1)
to allow at most $K(J)$ choices inside. Dividing these counts
gives the upper bound
$$
 \frac{\binom m{33}}{\binom{34}d}
        \operatorname{avg}_{J\subset S_V,\,|J|=34} K(J).
$$
Multiplying by $h(l)$ leaves exactly $\sum_J K(J)$.
Any 34-set determines at most one formula since multiplying a
difference by $Y$ gives a polynomial of degree at most 33.
A selector determines its message and its level for a given
formula is unique. Thus we can sum over all formulas for fixed
anchors by taking the whole 254-label grid outside those anchors
just once. Summing over anchors proves (2).

Now replace $\ell_i$ by $t_i=\min(\ell_i,25)$ and put
$N=\sum_i\binom{t_i}2$. All functions just used are nondecreasing.
Set
$$
 A=\frac{2(\binom{34}{17}-\binom{34}{10})}{34\cdot15},
 \qquad
 r=221\max_{1\le l\le25}
 \left(\frac{l-1}2-\frac{\binom{34}{\min(l,17)}}{34A}\right).
$$
We have $\sum_i h(t_i)\ge A(N-r)$ since $\sum t_i\le221$.
For each $i$, $\sum_{j\ne i}e(t_j)\ge N-110-300$ by counting
all possible antipodes and omitting one level.
The left summand of (2) for this message is therefore at least
$A(N-r)_+(N-410)_+$. The function is convex since $r>410$.
The replay gives $r<1501$ and $A(1501-r)(1501-410)>C$.
Jensen now proves $\mathbb E_T N<1501$.

## 5. The cost of truncating at 25

For each fixed formula $V$, both the leading coefficient and
coefficient of $1/Y$ are fixed. Thus all corresponding selectors
have the same product, even though different formulas may use
different products. Put
$$
 b_m=\frac{34}{m-33}\left(\binom{m-33}2-\binom{25}2\right).
$$
For $59\le m\le91$ use exactly the markings of Section 4 with
$d=17$, now counting selectors with the prescribed product on
the power grid. Given the exterior part, the number of choices
inside $J$ is at most
$$
 \binom{34}{17}\,(1+F(J))/256
$$
by character orthogonality on the **order-256** group. Here $F$
is the sum over nontrivial characters of the absolute normalized
17-subset averages on $J$. The calculation of
[the grid moment](list-product-samples.md#3-an-exact-second-moment-independent-of-the-word),
with 34 and 17 in place of 29 and $k$, gives
$\mathbb E F^2\le E$ on the 254 labels, with $E<0.0000111$.
Multiplying the selector count by the excess in parentheses in
$b_m$ gives at most $b_m\sum_{J\subset S_V}(1+F(J))/256$,
with the sum over 34-sets.

Bound the fraction of 34-sets occurring for each **exact** size
$m$ by
$$
 p_m=\min_j
 \left\lfloor\frac{(254-j)(m-33)}
 {(m-j)^2-(254-j)(33-j)}\right\rfloor
 \frac{\binom{254}j\binom m{34}}{\binom mj\binom{254}{34}},
$$
taking $0\le j\le33$ with positive denominator. Indeed condition
on any $j$ sites. The supports through them have remaining size
$m-j$ and pair intersections at most $33-j$. Counting the
squared site incidences as in the
[weighted argument](list-product-samples.md#4-larger-supports-and-the-cost-of-their-samples)
gives the displayed integer bound. Then sum over the conditioning
sets. Using uniqueness on 34-sets and Cauchy, the mean excess
for these sizes costs at most
$$
 \frac{\binom{254}{34}}{256B}
 \left(\sum_m p_m b_m+\sqrt{E\sum_m p_m b_m^2}\right).
$$

At most 182 formulas have size at least 92 by the same intersection
bound. Outside a largest one their sizes are at most 143 by the
pair intersection cap. Each of those formulas costs at most
$\binom{143}{32}\binom{110}2/33$ before dividing by $B$, since
distinct messages have disjoint 32-subsets. The largest costs
at most $2^{22}U_{33}\binom{221}2$ by the
[uniform anchor bound](list-uniform-anchor.md), since we can
rotate the query label to one. Together with the preceding display
this gives mean excess less than 64, proving
$$
 \mathbb E_T N_T<1565 .
$$

## 6. The resulting exchanges

Use the [reciprocal pricing argument](list-exchange-cycles.md#5-keeping-the-full-distribution-of-product-counts)
with $\lambda=37/5$ and $\beta=1/2$. It is purely combinatorial
up to the bound on equal-level pairs. With the notation there the
uniform mean of $G$ exceeds 4539.96, the variance is below 1718.47
and the loss from conditioning on marked shadows is below 134.033.
The mean number of antipodal deletions is below 4.655. The exact
calculation gives
$$
 \mathbb E_T (P_T+D_T/2)>2086.5,
$$
where $P_T$ counts distinct product-preserving gains from
nonantipodal deletions and $D_T$ counts ordinary labelled exchanges.
Every product-preserving gain has equal nonzero $U_T$ values at its
two sites by subtracting the messages on their common 31 labels.
Thus $P_T\le N_T$ and $\mathbb E_T D_T>1043$.

Finally the [girth bound](list-exchange-cycles.md#4-what-the-ordinary-exchanges-force)
allows fewer than 752 edges to remain after deleting one edge per
short cycle until none of length at most six remains, counting
parallel pairs as two-cycles. The cycles obtained are independent
since each has an edge absent from all later ones. The count
$1043-752=291$ refers to this binary cycle space. Even at BLS, where
we know how to lift the equations of these cycles, their algebraic
independence does not follow.

## Reproduction

Run the [exact replay](../../../scripts/probes/probe_list_ratio_samples.py)
with C++17 and Python available. It builds the ratio enumerator
in a temporary directory. All roots needed in upper bounds use
outward integer rounding. The underlying transfer to the
auxiliary field uses the separate
[height certificate](list-ratio-height.md#3-integer-verification).

~~~sh
python3 -B scripts/probes/probe_list_ratio_samples.py
~~~

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListRatioSamples.lean)
covers the ordering inequality, high-bias bound, level cross
terms, tangent and final linear implication. The Fourier proof,
finite certificates and theorem assembly are separate from these
Lean checks.
