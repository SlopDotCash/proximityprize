# Endpoint spectrum forces a common abelian chart with the same large values

Use the [convolution argument](paley-scaling-convolution.md), along a sequence
of primes with $N=p^{1/5+o(1)}$. Suppose $Z$ is either ratio,
$|H|=p^{1/2+o(1)}$, and
$$
 f(z)=|H|^{-1}\sum_{\theta\in H}c_\theta\theta(z),
 \qquad |c_\theta|\le1,\qquad t=\mathbb E|f(Z)|=p^{-o(1)}.
$$
Then some subsets $A'\subseteq A,C'\subseteq C$, both of size $N^{1-o(1)}$,
satisfy both of the following.

* In a common additive, split multiplicative or nonsplit torus chart,
  the union $S'=A'\cup C'$ satisfies $|S'S'|=N^{1+o(1)}$ in group notation.
* At least $N^{4-o(1)}$ ordered distinct quadruples on $A',C'$ satisfy
  $|f(Z)|\ge t/2$. Thus **the same coefficients** retain a subpower
  mean absolute value.

The chart identifies the regular orbit of a full translation group or
maximal projective torus with that abelian group, using any origin in
the orbit. The other points, at most two, are omitted from $S'$.
This is a written inverse theorem for the spectral test. It does not
assert that a restricted sum with arbitrary preassigned signs remains
large, or give the unrestricted Paley bound.

## Keeping track of good sextuples

Call a quadruple good when $|f(Z)|\ge t/2$. Use
$W=\mathbf1_{\rm good}\overline{f(Z)}/|f(Z)|$, zero off the good set.
Then the average over $H$ of $|D_\theta|$ in the convolution argument
is at least $t/2$. Hence $d_i\ge t/4$ for some $i=p^{1/2+o(1)}$.
In the six-site matrix, set an entry to zero unless its defining
quadruple is good. The lower bound for the mean still holds because
$W$ vanishes on every deleted entry. Call the distinct sextuple good
if all four matrix entries have good underlying quadruples.

Let $T$ count ordered pairs of good sextuples having the same array.
The Cauchy step now uses the squared norm of the array subprobability
from good sextuples, namely $O(T/N^{12})$. Thus for every fixed $k$,
$$
 d_i^{12(k+1)}\ll N^{-4}+N^{-12}T Q_k^2 p^{2+o(1)}.
$$
For any fixed $\epsilon>0$, the iteration with $N=p^{1/5+o(1)}$
gives some fixed $k$ with $Q_k\le p^{-1/2+\epsilon}$ eventually.
Consequently $T\ge N^{12}p^{-1-2\epsilon-o(1)}$. Letting
$\epsilon$ decrease after taking the lower limit of logarithmic
exponents gives $T\ge N^{7-o(1)}$.

Put $S=A\cup C$. Each matching pair gives one projectivity $g$.
Let $k_g=|gS\cap S|$ and $t_g$ count good input sextuples whose
images under $g$ are also good sextuples with the designated colors.
Then $\sum t_g=T$ and $t_g\le k_g^6$. For $K\le k_g<2K$ the
[rich projectivity bound](paley-rich-projectivities.md) and the triple
count at bounded occupancy give a total $O(N^6 K)$. A maximizing
dyadic group has $K=N^{1-o(1)}$ and at most $N^{1+o(1)}$ maps.
Keeping those at or above half the group mean yields a family $R$
of size $N^{1+o(1)}$ with $t_g\ge N^{6-o(1)}$ uniformly.

## Concentrating the maps

Cauchy on the image sets $S\cap gS$ shows
$\sum_{g,h\in R}k_{g^{-1}h}\ge N^{3-o(1)}$.
Hence $N^{2-o(1)}$ ordered pairs have $k_{g^{-1}h}\ge N^{1-o(1)}$
(take half the mean), with only $N^{1+o(1)}$ possible quotients by
the rich bound. The product energy of $R^{-1},R$ is therefore
$N^{3-o(1)}$ by Cauchy. By the noncommutative
[Balog–Szemerédi–Gowers theorem in Kowalski, Theorem A.3.7](https://people.math.ethz.ch/~kowalski/expander-graphs.pdf#page=210),
some translate of a symmetric approximate subgroup $B$ contains
$N^{1-o(1)}$ members of $R$, with $|B^j|=N^{1+o(1)}$ for each fixed
positive $j$. A right translate can be written as a left translate
after conjugating $B$.

For clarity we reduce $B$ to abelian pieces. Write
$B_0=B^2\cap\mathrm{PSL}_2(\mathbb F_p)$. It covers $B$ by at most two
left translates, using the two determinant classes. The full preimage
of $B_0$ in $\mathrm{SL}_2(\mathbb F_p)$ is symmetric of size
$N^{1+o(1)}$ with tripling $N^{o(1)}$. By
[Helfgott's growth theorem, Kowalski, Theorem 6.6.1](https://people.math.ethz.ch/~kowalski/expander-graphs.pdf),
it cannot generate the full group, whose order also exceeds its
triple product size. By [Dickson's classification, Theorem B.2.2](https://people.math.ethz.ch/~kowalski/expander-graphs.pdf#page=216),
the generated group lies in a Borel group or a torus normalizer,
since bounded groups cannot occur. A torus normalizer is covered by
two cosets of the corresponding projective torus.

In the Borel case conjugate $B_0$ into the affine group and let
$L$ be its set of slopes. If $B_0$ commutes, it consists of translations
or has a common finite fixed point (use any member of slope different
from one). Otherwise a commutator in $B_0^4$ is a nonzero translation.
Write $V$ for the set of translation parameters in $B_0^6$.
Conjugating that commutator gives $|V|\ge |L|$, while taking quotients
within the largest slope fiber gives $|V|\ge |B_0|/|L|$.
Also $V+LV$ consists of translations in $B_0^{14}$, so multiplying by
one member of each slope gives $|L|\,|V+LV|\le |B_0^{15}|$.
Thus $|V+LV|\le N^{o(1)}|V|$. The $|L||V|$ lines
$y=\ell x+v$ with $\ell\in L,v\in V$ each hit
$V\times(V+LV)$ in $|V|$ points. By
[Lewko's incidence theorem](https://arxiv.org/pdf/2609.27023#page=2),
$$
 |L||V|^2\le N^{o(1)}\left(
 |L|^{2/3}|V|^2+|V|^2+|L||V|+|L||V|^3/p\right).
$$
As $N^{1/2-o(1)}\le |V|\le N^{1+o(1)}$, this forces $|L|=N^{o(1)}$.
Each slope fiber lies in one translation coset.

In every case we may retain $R'=xD\subseteq R$ with $|D|=N^{1-o(1)}$,
where $D$ lies in one of the stated abelian groups and $|DD|\le N^{1+o(1)}$.
Indeed pigeonhole the cosets and translate the retained piece back by
one of its members, so all differences lie in $B_0^2$ up to the same
chart change.

## Retaining the statistic

The maps of $R'$ still give $N^{7-o(1)}$ good matches. Dropping input
sextuples using any exceptional point costs at most $O(N^5|R'|)$.
Hence $N^{6-o(1)}$ good input sextuples each match under at least
$N^{1-o(1)}$ maps of $R'$. Projecting to the first matrix entry loses
at most $N^2$ choices. This leaves $N^{4-o(1)}$ good quadruples such
that each of their four sites has at least $N^{1-o(1)}$ distinct
images of the correct color under $R'$, by freeness of the regular
orbit.

Independently sample one target of the correct color for each of
the four positions. Each retained quadruple has probability $N^{-o(1)}$
that each site can be sent to its sampled target, allowing a different
map per position. Fix targets preserving $N^{4-o(1)}$ quadruples.
The possible inputs at each position lie in a translate of $D^{-1}$
in the chart, since $xdz=y$ forces $z=d^{-1}x^{-1}y$ in action
notation. Take $A',C'$ to be the participating sites. Their union
is covered by four translates of $D^{-1}$, which proves the doubling
claim as the chart group is abelian.

## An interval below one fifth

For any fixed $\epsilon>0$ there is $\eta>0$ with the following
conclusion for sufficiently large primes. Suppose
$p^{1/5-\eta}\le N\le p^{1/5+\eta}$ and in every chart above
the mixed energy on the regular parts obeys
$$
 \#\{(a,c,a',c')\in A\times C\times A\times C: ac=a'c'\}
 \le N^{3-\epsilon}.
$$
Then for both choices of $Z$, every $|H|\le p^{1/2+\eta}$ and
every $|a_\theta|\le p^{-1/2}$ give
$$
 \mathbb E\left|\sum_{\theta\in H} a_\theta\theta(Z)\right|
 \le p^{-\eta}.
$$
Indeed otherwise take $\eta\to0$ through a sequence of counterexamples
with primes tending to infinity. The triangle inequality forces
$|H|\ge p^{1/2-\eta}$, and taking $c_\theta=\sqrt p\,a_\theta$ gives
$t\ge p^{-2\eta}$. Apply the inverse theorem. In the resulting chart,
Cauchy gives mixed energy at least
$|A'|^2|C'|^2/|A'C'|=N^{3-o(1)}$, a contradiction.
## Simultaneous multiplicative structure of the ratios and frequencies

At the endpoint the good quadruples in the theorem can also be
required to satisfy $Z\in U$ for one set
$U\subseteq\mathbb F_p^\times$ with
$$
 |U|=p^{1/2+o(1)},\qquad |UU|\le p^{1/2+o(1)}.
$$
The set $H$ itself contains $J$ of size $p^{1/2+o(1)}$ with
$|J/J|\le p^{1/2+o(1)}$. Here is a joint extraction, preserving
the lower threshold $t/2$ in the definition of good quadruples.

With $W$ as in the proof, let $I\subseteq H$ consist of characters
with $|D_\theta|\ge t/4$. Then $|I|=p^{1/2+o(1)}$. For any fixed
positive integer $k$ choose unit phases in
$P_k(x)=\sum_{\theta\in I}a_\theta\theta(x)$ aligning
$a_\theta D_\theta^k$. Hölder and interpolation give
$$
 |I|(t/4)^k
 \le \|\nu^{*k}\|_{4/3}\|P_k\|_4
 \le Q_k^{1/4}((p-1)E(I))^{1/4},
$$
where $E(I)$ counts $\theta_1\theta_2=\theta_3\theta_4$ on $I$.
Indeed $\|\nu^{*k}\|_1\le1$, and character orthogonality bounds the
fourth power by discarding unit phases. Taking $k$ fixed for each
$\epsilon>0$ with $Q_k\le p^{-1/2+\epsilon}$ eventually yields
$E(I)\ge p^{3/2-o(1)}$. Apply the same Balog–Szemerédi–Gowers
theorem in the character group to obtain the indicated $J\subseteq I$.

Now take
$P(z)=|J|^{-1}\sum_{\theta\in J}a_\theta\theta(z)$ with new
unit phases aligning $a_\theta D_\theta$ and put
$U=\{z:|P(z)|\ge t/8\}$. Since $\mathbb E WP(Z)\ge t/4$,
at least a fraction $t/8$ of all quadruples are good and in $U$.
For $x,y\in U$, grouping $P(x)P(y)$ by $d=\phi/\theta$ gives
$$
 (t/8)^2 |J|^2\le\sum_{d\in J/J}
 \left|\sum_{\theta\in J,\ d\theta\in J}
      a_\theta a_{d\theta}\theta(xy)\right|.
$$
Apply Cauchy on $d$, square the original inequality, sum once per
distinct $xy$ and use Parseval. This yields
$$
 |UU|(t/8)^4 |J|^4\le |J/J|(p-1)|J|^2.
$$
The same calculation for $k$ factors, grouping by the $k-1$ ratios
of indices to the first, gives for each fixed positive integer $k$
$$
 |U^k|(t/8)^{2k}|J|^{2k}\le |J/J|^{k-1}(p-1)|J|^k.
$$
In particular $|U^k|\le p^{1/2+o(1)}$. For the lower bound after
enlarging $U$, let $\lambda$ be the subprobability law of ratios
on good quadruples in $U$, of mass at least $t/8$. By Cauchy,
$|U^k|\ge(t/8)^{2k}/\|\lambda^{*k}\|_2^2$.
The convolution iteration applies to this indicator weight, so for
each fixed $\epsilon>0$ some fixed $k$ gives
$|U^k|\ge p^{1/2-\epsilon-o(1)}$ while
$|U^{2k}|\le p^{1/2+o(1)}$. Choose $k$ along the sequence by
diagonalization, using $\epsilon=1/j$ and passing to the next fixed
$k$ only once both bounds are within $1/j$ of their limiting
exponents. For any $u_0\in U$ the translate $u_0^{1-k}U^k$
contains $U$ and satisfies the two claimed cardinality bounds.

Finally, to retain the common chart at the same time, use
$W'=\mathbf1_{\rm good}\mathbf1_{Z\in U}\overline{P(Z)}/|P(Z)|$
with the usual zero convention. The average of $|D_\theta|$ for
this new weight over $J$ is at least $(t/8)^2$. Repeat the good
sextuple and chart argument with this weight and require both
conditions in each entry. This gives the simultaneous conclusion.
