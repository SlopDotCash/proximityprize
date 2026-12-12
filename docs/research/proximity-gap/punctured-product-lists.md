# One exceptional deletion and the exact maximum at $k+1$ hits

Let $n$ be a power of two, $k=n/d$ with $d\in\{2,4,8,16\}$,
and $G$ the group of $n$th roots of unity in a field of characteristic $p$.
At every positive width the maximum number of degree-below-$k$ messages
agreeing with one word on **at least** $k+1$ joint sites is
$$
                  P=\binom n{k+1}/n
$$
whenever one of the following conditions holds.

* $n\ge32768$ and $p>21n/5$.
* $n\ge64d^2$ and $p>43n/7$. This starts at lengths $256,1024,4096,16384$.
* $n\ge16d^2$ or $d=2$ and $n\ge16$, provided in either case $p>54^{n/8}$.

These are sufficient characteristic bounds. In the first range all
other centres have fewer than $0.999P$ members, or $0.992P$ if
$p>32n$. In all three ranges the maximizing centres on $G$ are
exactly $a(X^k-\gamma/X)$ plus a codeword, with $a$ a nonzero vector
and $\gamma\in G$. Rescale the variable for any coset.

These are written results with a [reproducible verifier](../../../scripts/probes/punctured_product_lists.py).
The [Lean lemmas](../../../ArkLib/Research/ProximityGap/Frontier/PunctureProduct.lean)
cover adjacent moment vanishing, the one-step double count and the numerical
length-16 recurrence on supplied bounds. See [the earlier result](average-involution-list.md)
for $n\ge2^{24}$, including sharper non-maximizer estimates at $2^{30}$.

## Why delete one site at a time?

When a particular set of $k+3$ sites remains, an exceptional involution
can leave many pairs. The earlier proof detects that event through
the error weights of each large agreement set. Instead we can ask
how the receiving word itself changes as sites are removed. The
involution with many reciprocal pairs corresponds to the vanishing
of a middle moment. On a longer word, the analogous property is that
**all** middle moments vanish. It survives every further deletion.
A word outside that family has at most one deletion that enters it.

This asymmetry gives a useful choice of scale. Stop the random deletions
when the length is $k+17$. The small residual list problem then involves
only sixteen errors. One can bound its genuinely exceptional product
classes by Fourier analysis, while the other centres admit thirteen
short deterministic steps down to three errors. The choice of sixteen
balances two losses. Stopping too early costs too much in the deterministic
steps. Stopping at just two errors makes the product classes on a random
sample too uneven. The contribution here is the use of this intermediate
sample and the deletion rule together. No claim of priority is needed
for the individual interpolation or concentration inequalities.

## The deterministic steps

Use a scalar word, possibly over an extension field. For $A\subseteq G$
of size $m=k+1+e$ let $Z_A=\prod_{x\in A}(X-x)$ and
$$
               s_i=\sum_{x\in A}\frac{x^i w(x)}{Z'_A(x)}
                    \qquad (0\le i\le e).
$$
By interpolation these functionals annihilate all messages of degree
below $k$. The Vandermonde matrix has rank $e+1$, so their joint kernel
is exactly the code. Call the syndrome pure if $s_1=\cdots=s_{e-1}=0$.
For $e\ge2$ the pure centres are $aX^k+b/X$ modulo the code. Indeed
$X^k$ has only $s_e=1$ nonzero, and $1/X$ has only
$s_0=-1/Z_A(0)$ nonzero by partial fractions.

If either coefficient is zero the list has at most one member, by
multiplying the difference by $X$ when necessary. Otherwise
$aX^{k+1}+b-Xf$ is a polynomial of degree $k+1$ with fixed constant
and leading terms. Each listed message is specified by a $(k+1)$-set
with a prescribed product, and every such set works by solving for $f$.
The complementary $e$-sets also have a prescribed product. On the full
group, rotation is transitive on product classes since $k+1$ is odd,
giving exactly $P$ for each attainable product.

Deletion of $x$ replaces $s_i$ by $s_{i+1}-xs_i$ since
$Z_A=(X-x)Z_{A\setminus\{x\}}$. For $e\ge3$ two distinct deletions
producing pure syndromes force $s_i=s_{i+1}=0$ for each $1\le i\le e-2$,
so the parent was already pure.

Let $T$ bound the transpositions in the given site set of any
non-dihedral projective involution, meaning one other than negation
or $x\mapsto b/x$. This bound holds on every subset. For $e=2$,
a word with errors $x,y$ gives
$$
        s_0xy-s_1(x+y)+s_2=0,\qquad s_0s_2-s_1^2\ne0 .
$$
The determinant is the product of the two nonzero error amplitudes
times $(x-y)^2$. Thus the pairs are transpositions of
$(s_1X-s_2)/(s_0X-s_1)$. Each pair determines at most one message.
A member with fewer than two errors excludes any other by minimum
distance four. For $e=3$ on a nonpure parent, at most one deletion gives
$s'_1=0$. At most one gives $s'_0=s'_2=0$, since two such deletions
would annihilate all four parent moments. Therefore at most two child
lists need the full bound $\lfloor(m-1)/2\rfloor$.

Let $F_e$ bound the nonpure list and $P_e$ the pure list over all
subsets of size $k+1+e$ under consideration. Every member survives
at least $e$ deletions, because deleting an error suffices and a
member with fewer than $e$ errors survives every deletion. Thus with
$m=k+1+e$ at each step,
$$
\begin{aligned}
 F_3&=\left\lfloor\frac{(m-2)T+2\lfloor(m-1)/2\rfloor}{3}\right\rfloor,\\
 F_e&=\left\lfloor\frac{(m-1)F_{e-1}+\max(F_{e-1},P_{e-1})}{e}\right\rfloor
                  \qquad(e\ge4)
\end{aligned}
$$
are valid, taking $T\ge1$. In the first inequality we can always cap
the ordinary bound at the full matching size.

Since an $(e-1)$-subset extends to at most one $e$-set with prescribed
product, $P_e\le\binom m{e-1}/e=\binom me/(k+2)$. Write
$f_e=F_e/\binom me$. For $e\ge4$ we obtain
$f_e\le f_{e-1}+1/(m(k+2))$. At $e=3$ the first formula gives
$f_3\le 2(T+1)/k^2$. Consequently
$$
                     f_{16}\le(2T+15)/k^2.                 \tag{1}
$$

## A random intermediate set

Write $n=32768\lambda$, $r=16/d$, $k=2048\lambda r$,
$a=\lambda r^2$, so $k^2=128an$. Keep a uniform set $A$ of $m=k+17$
sites, by random successive deletions. From a nonpure original word,
the probability that the survivor remains nonpure is at least
$\prod_{j=m+1}^n(1-1/j)=m/n\ge1/16$. We bound two bad events without
conditioning on that survivor.

### Transpositions

By [the subgroup graph bound](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean)
`cubic_graph_graded` at $u=32$, each relevant involution has at most
$3n/64$ transpositions on $G$. Here $32^3\le n$ and
$32^2-1+31n<p$. There are at most $n^4$ such maps with two or more
transpositions, since two disjoint pairs specify three images.
If $X$ counts surviving pairs of a fixed map and $(z)_j$ denotes a
falling factorial, then for $j=41a$
$$
 \mathbb E(X)_j\le\big((3n/64)(m/n)^2\big)^j\le(Ca)^j,\quad
 C=\frac{3\cdot32768}{64}\left(\frac{2065}{32768}\right)^2 .
$$
Each ordered choice of $j$ pairs requires all $2j$ sites.
Group the factors in $(48a)_{41a}$ into blocks of length $a$ to get
$(48a)_{41a}\ge a^{41a}(47)_{41}^{a}$.
The checked inequality $2^{80}C^{41}<(47)_{41}$ gives
$$
 \Pr(\exists X\ge48a)\le n^4\,2^{-80a}\le 2^{-20}
$$
using $\lambda\le2^{\lambda-1}$. Otherwise take $T=48a-1$ in (1).
Then $nf_{16}\le109/128$.

### Product classes

Identify $G$ with an abstract cyclic group and take its complex
characters. For each nontrivial $\chi$ let $S=\sum_{x\in A}\chi(x)$.
For either real or imaginary part $Z$ of a uniform character value,
$\mathbb E Z=0$ and $\mathbb E e^{tZ}\le\cosh(t)\le e^{t^2/2}$ by
convexity on $[-1,1]$ and the series expansion. The same exponential
bound to power $m$ applies to the sum without replacement. Indeed
for positive numbers the average product over distinct $m$-subsets is
at most the $m$th power of their mean. At fixed sum, replacing any
two unequal positive entries by their mean increases the elementary
symmetric sum by their squared half-difference times the elementary
sum of order $m-2$ on the rest. The maximum on the compact nonnegative
simplex is positive and has at least $m$ nonzero entries, so the same
argument rules out both unequal entries and zeros there.

Set $\beta=1/(4\lambda^{1/4})$. Exponential Markov applied to both
signs and both parts at threshold $m\beta/\sqrt2$ gives
$\Pr(|S|>m\beta)\le4e^{-m\beta^2/4}$. Thus with probability of failure
at most $4n e^{-32\sqrt\lambda}<2^{-28}$ all characters satisfy this
bound simultaneously. The expression decreases for $\lambda\ge1$,
and the verifier uses a partial sum of the exponential at 32.

Let $E_j$ be the elementary symmetric sum of the $m$ sampled character
values. Write $c=1/(3\lambda^{1/4})$. For $0\le j\le16$,
$|E_j|\le\binom mj c^j$. To prove it use Newton's identities, with
the first power sum bounded by $m\beta$ and every later one by $m$.
After division by $m\binom m{j-1}c^{j-1}$ the terms of order at least
two are bounded by a geometric sum of ratio
$\rho=15/((m-14)c)\le45/(2048\lambda^{3/4})$.
The required inequality follows from
$$
 \beta+\frac{\rho}{1-\rho}
 \le (1/4+45/2003)\lambda^{-1/4}
 < (1-15/2048)c \le \frac{m-j+1}{m}c .
$$
Fourier inversion on the group shows that on this event every
sixteen-subset product class has density at most
$(1+(n-1)c^{16})/n\le(1+32768/3^{16})/n$.
This also covers a pure list of size one.

### Returning to the original word

For each original list member fix just one $(k+1)$-set of hits.
It survives on $A$ with probability at least
$\binom m{k+1}/\binom n{k+1}$. Consequently the global list divided
by $P$ is at most the expected sample list times $n/\binom m{16}$.
Even on either bad event this normalized size is at most $16$.
Pad the error sets to size sixteen. Two such sets cannot share fifteen
sites, as their union would have size at most seventeen and the minimum
distance is eighteen. Counting their fifteen-subsets gives at most
$\binom m{15}/16$ words, hence the allowance $n/(k+2)\le16$.
The expected ratio for a nonpure parent is at most
$$
 1-\frac{1-109/128}{16}+\frac{32768}{3^{16}}
       +16(2^{-20}+2^{-28})<0.992.
$$
This uses no independence between the purity and concentration events.

## A tail bound that charges only the excess

The following refinement allows smaller characteristics and shorter
lengths. Stop at $m=k+1+h$ sites, $h\ge3$. Write $Y$ for the maximum
number of surviving transpositions among non-dihedral involutions,
with a minimum of one. This bounds every descendant. The same padding
and packing proof as above gives normalized list size at most $1/(k+2)$
at every intermediate length, for arbitrary centres. The first step
has $f_3\le 2(Y+1)/((k+4)(k+3))$ since $k$ is even. In each further
step reserve one child for the packing bound. Multiplying the normalized
recurrence by the current length and summing gives
$$
 n f_h \le b(Y),\qquad
 b(t)=\frac n m\left(\frac{2(t+1)}{k+3}+\frac{h-3}{k+2}\right),
 \qquad s=\frac{2n}{m(k+3)} .
$$
This applies to a nonpure survivor. Suppose $b(t)<1$ and the expected
largest product class among $h$-sets in the sample is at most
$(1+\eta)\binom mh/n$. The relative excess of that largest class over
the mean is always nonnegative, even if the sample is nonpure.
The nonpure event has probability at least $m/n$. On that event
$b(Y)\le b(t)+s(Y-t)_+$. Thus for a nonpure original centre
$$
       L/P\le 1-(m/n)(1-b(t))+\eta+s\,\mathbb E(Y-t)_+.       \tag{2}
$$
This is the reason for keeping the slope. An extra pair costs much
less than abandoning a sample altogether.

If the global counts $t_g$ of transpositions for the maps are at most
an integer $M$, then $\sum_g\binom{t_g}2\le3\binom n4$ since two pairs
specify the map. For $2\le j\le M$ this gives
$$
 \mathbb E\binom Yj\le
 \frac{3\binom n4\binom Mj}{\binom M2}\,
 \frac{\binom m{2j}}{\binom n{2j}} .
$$
Indeed bound the maximum by the sum and compare each
$\binom{t_g}j/\binom{t_g}2$ to its value at $M$. For $j\le t+1$
the largest ratio $(x-t)/\binom xj$ on integers $x>t$ occurs at
$x=\max(t+1,\lfloor jt/(j-1)\rfloor)$ by comparing consecutive
terms. This converts the displayed bound directly to a tail estimate.

### Large lengths in smaller characteristic

For $n\ge32768$, keep $h=16$ and the notation $\lambda,r,a,\beta,c$
from the large-sample proof. Its product estimate gives
$\eta\le 32768/3^{16}+16\cdot 2^{-28}$. Use the
[rectangular graph theorem](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean)
with parameters $A=\lfloor n/5\rfloor,B=15,C=5,D=74$. We have
$AC\le n$, $D(A+D-1)<BAC$ since $A>5402$, and $A-1+4n<p$.
Thus $2Dt_g\le A-1+n(C+B-2)$, giving the real bound $M=91n/740$.

With real $M$ the cruder falling factorial estimate
$\mathbb E(Y)_j\le n^4[M(m/n)^2]^j/(4M^2)$ follows by bounding
$(t_g)_j$ by $(t_g)_2 M^{j-2}$. Put
$N=32768$, $M_0=91N/740$, $K=N^4/(4M_0^2)$,
$\mu=M_0(2065/N)^2$, $z=\mu^{39}/(52)_{39}$.
With $t=53a,j=39a$ we have $M(m/n)^2\le\mu a$.
Summing the falling factorial tail from $t+1$ to infinity gives
$$
 \mathbb E(Y-t)_+\le
 \frac{\mathbb E(Y)_j}{(j-1)(t)_{j-1}}
 \le \frac{15}{38} K\lambda^2 z^a .
$$
The first inequality telescopes successive reciprocal factorials.
The second uses $(53a)_{39a}\ge a^{39a}(52)_{39}^a$ and
$(t-j+1)/(j-1)\le15/38$. Since $z<1/2$,
$\lambda^2 z^a/a\le z$. Also $b(t)\le121/128$ and $s\le1/(64a)$.
Substitution in (2) gives the checked bound
$1-7/2048+\eta+15Kz/2432<0.999$ using the displayed upper limit for $\eta$.

### Exact second moments for shorter lengths

Use $h$ between five and seven. Let $D_i$ count ordered pairs of
disjoint $i$-sets in $G$ with the same product, including $D_0=1$.
We can compute this sequence without enumerating subsets. For $r\le h$
$$
 \sum_{i=0}^r D_i\binom{n-2i}{r-i}
   =\frac1n\sum_{u\mid\gcd(n,r)}\varphi(u)\binom{n/u}{r/u}^2 .
$$
The left side groups pairs by common part. On the right use character
orthogonality and the coefficient of degree $r$ in
$(1-(-z)^u)^{n/u}$ for a character of order $u$. This is a triangular
recurrence with unit diagonal. Write $N_g$ for the number of
$h$-subsets of the sample with product $g$ and $J=\binom mh$.
A pair with $i$ elements exclusive to each set uses $h+i$ sites.
Consequently
$$
 S=\mathbb E\sum_g N_g^2=
 \sum_{i=0}^h D_i\binom{n-2i}{h-i}
             \frac{\binom m{h+i}}{\binom n{h+i}} .
$$
Since the deviations $N_g-J/n$ sum to zero, the square of their
maximum is at most $(n-1)/n$ times their sum of squares by
Cauchy–Schwarz on the other $n-1$ entries. Another application to
the expectation gives $\eta=\sqrt{(n-1)(nS/J^2-1)}$ in (2).
This avoids needing a concentration event for each character.

The verifier checks this moment against every sample for $n=4,8$
and then checks (2) by squaring a positive rational margin. Its
table covers each power of two from $64d^2$ through $16384$.
The parameters $B,C,D$ there use $A=\lfloor n/C\rfloor$ and
$M=\lfloor(A-1+n(C+B-2))/(2D)\rfloor$. All hypotheses of
`rectangular_graph_all_graded` are checked using $p>43n/7$.
For example, at $n=16384,d=16$ take $B=48,C=7,D=298$,
$M=1460,h=6,j=24,t=28$. Even after both excess allowances the
ratio is less than $0.999$. The verifier also covers $16d^2,32d^2$
using $t=3$ and zero tail under the determinant condition below.

## Dyadic transfer and five small half-rate cases

For $n=16,32,64,128,256$ the verifier checks that $T=3$ suffices
over a reference field of prime order $998244353$. Here is why
that implies the assertion in the stated characteristics.

An unordered pair $(a,b)$ gives the point $(ab,a+b)$. The transpositions
of a fixed involution lie on a line by the equation for $s_0,s_1,s_2$.
Inversion gives equal products and negation gives sums zero.
Rotate one pair to $\{1,g^j\}$ with $1\le j\le n/2$ for a primitive
root $g$. For every disjoint second pair count the slope from this point,
omitting the two special cases. The maximum number of occurrences per
slope is two. Finite slopes with two points sharing an endpoint could
also arise from a degenerate equation, but a degenerate symmetric equation
factors as a condition that one endpoint is fixed. Two disjoint pairs
exclude this. Thus the count bounds all non-dihedral involutions.

Take three of any hypothetical four disjoint transpositions in
characteristic $p$. Lift their exponents to complex $n$th roots.
Write $D$ for the determinant with rows $(1,a+b,ab)$.
It reduces to zero at the primitive root $g$ in the given field.
Inverting all endpoints changes $D$ to $-D/\prod ab$ by row scaling
and column reversal. Thus it also vanishes at $g^{-1}$.
The integral matrix of multiplication by $D$ on
$\mathbb Z[z]/(z^{n/2}+1)$ has rank deficiency at least two modulo $p$.
Indeed the two evaluations give independent functionals annihilating
the image after extending the field. Rank is unchanged by extension.
Hence $p^2$ divides the integer determinant of this matrix by Smith
normal form. That determinant is the product of the values of $D$
over odd powers of a primitive complex root.

Divide the middle column of the three-row determinant by $\sqrt 2$.
Each new row has squared length $2+|a+b|^2/2$, of average at most
three over those powers. The mean of $(a/b)^u$ over odd $u$ is zero
except for $a/b=-1$ or $1$, and the latter is excluded. Hadamard
and the arithmetic-geometric mean give geometric mean at most
$\sqrt{2}\,3^{3/2}=\sqrt{54}$ for the original determinants.
Their product has absolute value at most $54^{n/4}$. Therefore
$p>54^{n/8}$ forces the norm to vanish. The polynomial $z^{n/2}+1$
is irreducible over the rationals by Eisenstein after translation,
so every lifted minor vanishes at every primitive complex root.

The four pair points are now collinear over the complex numbers.
Two disjoint pairs rule out a singular projectivity as above, and
the cases of equal products or zero sums depend only on the exponents.
This contradicts [the dyadic seven-point theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicSevenProjectivities.lean)
`all_orders`, since eight distinct roots are matched and the only
nonidentity involutive scaling is negation. This proves $T\le3$
at every dyadic length under the determinant condition.
For the five enumerated lengths, reduction of the zero minors to
the reference field also gives the contradiction independently.

For $n=16$ we count product classes directly on each puncture.
For larger $n$ let $m=k+1+e<n$, $t=n-m$. A character of order $h$
has generating polynomial $(1-(-z)^h)^{n/h}$ on the whole group.
Divide by the factors of the $t$ missing sites. A coefficient of
degree $j$ of the inverse product has absolute value at most
$\binom{t-1+j}{t-1}$ by expansion of the geometric series.
There are $h/2$ characters of each order $h=2,4,\ldots,n$.
Consequently we may cap $P_e$ by the smaller of the previous packing
bound and the integer part of
$$
 \frac1n\left[\binom me+
 \sum_{h=2,4,\ldots,n}\frac h2
 \sum_{a=0}^{\lfloor e/h\rfloor}\binom{n/h}a
                \binom{t-1+e-ah}{t-1}\right],
$$
where $h$ runs through powers of two. This is at least one in the
cases tested since some product class is nonempty.

At length 16 the pure bounds at $e=3,4,5,6$ are $17,47,127,315$.
The nonpure recurrence gives $13,43,121,303,694$ for $e=3$ through
$7$. In particular the pure maximum $715$ is strict. At length 32
the nonpure bound is $16,070,629$ against $17,678,835$. The verifier
checks the strict comparison at the three remaining lengths.

## Interleaving and exact budget intervals

Map the vector word to a scalar over a rational function field using
independent indeterminates as coefficients. Distinct vectors remain
distinct and every joint agreement survives. Pure moments over this
field imply vanishing of the interior moments in every component.
If the resulting list has the scalar maximum, the condition
$b=-\gamma a$ likewise holds in every component by independence.
Conversely the scalar construction times a nonzero vector supplies
all $P$ words.

Write $B=\lfloor |F|/2^{128}\rfloor$ for the prize budget over a finite
field in any of the stated ranges. In all these cases
$$
             P\le B<\binom nk
             \quad\Longrightarrow\quad e_* = n-k .
$$
At $k$ hits distinct messages use disjoint $k$-subsets and the centre
$X^k$ attains $\binom nk$ by subtracting each monic $k$-root locator.
At $k+1$ hits we just proved the upper bound. If
$\lfloor\binom nk/\binom{k+2}2\rfloor\le B<P$, the first failure
is $n-k-1$ by counting the $k$-subsets at $k+2$ hits. Both conclusions
are for each individual code, at every positive width.

For length 16 and half rate the first interval covers budgets
$715$ through $12869$, including the previous gap $715$ through $1039$.
These are exact budget intervals. At the production length $2^{30}$
the budgets of the named primes and BLS are far smaller than the
lower endpoint of either interval.
