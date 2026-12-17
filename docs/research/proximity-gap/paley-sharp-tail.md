# A prime-field saving in the Paley exceptional-set exponent

This is a written result. The two arithmetic inputs are the [univariate Weil bound, Theorem A.1](https://link.springer.com/article/10.1007/s40879-021-00521-5) and, for primes only, the [signed determinant estimate](paley-signed-square-root.md#finite-row-estimate) at revision `a4504c6561`. We use the [seed catalogue](paley-seed-catalogue.md) and [rare-tail criterion](paley-rare-tail.md) there. All logarithms are natural.

For an odd field order $q$ let $P(x,y)=\chi(x-y)$, with $\chi(0)=0$. Take two uniformly random disjoint $L$-sets $A,B$ and write
$$
 C(A,B)=L^{-2}\max_{a_x,b_y\in\{\pm1\}}\sum_{A\times B}a_x b_y P(x,y).
$$
The same maximum is obtained with real weights bounded by one, since each coordinate can be maximized at an endpoint. In particular one can pad smaller witnesses by zeros. Fix $0<\epsilon\le1/4$ and put
$$
 L=\lceil q^\epsilon\rceil,\quad d=q^{-\epsilon/200},\quad
 s_0=L\sqrt d,\quad \lambda=1-\epsilon/200,\quad
 \mathcal P_q=\Pr[C(A,B)\ge d].
$$

Then
$$
 \boxed{\quad\log\mathcal P_q
 \le -\lambda s_0\log q +(2-\log 2+o(1))s_0
 \qquad(q\text{ prime}).\quad}                                  \tag{1}
$$
Take the logarithm of zero as $-\infty$. Over odd square fields the exact asymptotic is
$$
 \boxed{\quad\log\mathcal P_q
 = -\lambda s_0\log q +(2+o(1))s_0
 \qquad(q\text{ square}).\quad}                                 \tag{2}
$$
Thus the prime result gains a factor $2^{-s_0+o(s_0)}$ relative to the square-field asymptotic. The previous prime-field upper bound had leading coefficient $1/2$ in place of $\lambda$. Even (1) leaves open the factor $q^\eta$ in that leading coefficient needed by the rare-tail criterion.

In addition, attainment of the leading coefficient on any sequence,
$$
                 \log\mathcal P_q\ge-(\lambda+o(1))s_0\log q,       \tag{3}
$$
is equivalent to the existence of disjoint sets of sizes $q^{1/2-o(1)}$ on both sides with **unweighted absolute mean $1-o(1)$**. This inverse conclusion concerns the leading coefficient, without claiming that these witnesses attain the second-order term.

## 1. Two successive restrictions

We give the details since counting one small witness in isolation loses most of the gain. For any real response $h(x)=\sum_y w_y P(x,y)$ with $\|w\|_1\le1$ and $\|w\|_2\le N^{-1/2}$, take $r=\lceil 3/\epsilon\rceil$. The even moment bound is
$$
 \sum_x|h(x)|^{2r}\le (2r-1)!!\,qN^{-r}+(2r-1)\sqrt q .              \tag{4}
$$
Pair all-even tuples and apply Weil on each remaining tuple. A signed empirical seed of length $\lceil8\xi^{-2}\log(2q)\rceil$ approximates $h$ uniformly to error $\xi$ by the union bound and Hoeffding. Draw label $y$ with probability $|w_y|$, record its sign, and use a null label for any remaining mass. The empirical threshold set at absolute value $2\xi$ contains every response of magnitude at least $3\xi$, and (4) bounds its size using the original response at threshold $\xi$.

Use first $\tau=q^{-\epsilon/100}$ and the catalogue proof with $r_0=\lceil1/\epsilon\rceil$ in (4). Retain rows with thresholded response to the chosen column signs divided by $L$, then columns with thresholded response to the retained row signs divided by $L$. In the latter response give the removed rows weight zero. If $C\ge d$ the surviving bilinear sum is at least $(d-6\tau)L^2$. Each side lies in a seed set of size at most $q^{11/20}$, and there are only $\exp(O(\tau^{-2}\log^2 q))=\exp(o(s_0))$ pairs of instructions. The proof works over odd fields of any characteristic, as only the individual Weil estimate is needed here.

The probability of a surviving total size above $4s_0$ is $\le q^{-1.6s_0}$ for large $q$. Indeed each size is at least $dL/2$. For any pair of fixed seed sets the probability of containing $s,t$ such labels, respectively, is at most
$$
 \binom Ls\binom Lt q^{-(9/20)(s+t)}\exp(O(L^2/q)).
$$
Use the union bound on positions in an ordered draw without replacement. Since $\binom Ls\le(eL/s)^s$ and $s,t\ge dL/2$, the resulting exponent saves more than $0.4(s+t)$ in base $q$, including both instruction counts and the choices of sizes. Here and below a bad rectangle need only have one qualifying witness, so counting all witnesses gives upper bounds.

For total size at most $4s_0$, the surviving product is at most $4s_0^2$ and at least $(1-o(1))s_0^2$. Both sizes are bounded below by a constant times $s_0$. Repeat the ordered restriction on these two sides, dividing by their respective sizes before this second round and using $\xi=(\log q)^{-4}$. Each side now lies in a fixed seed set of size
$$
                    O_\epsilon(\sqrt q (\log q)^{8r})               \tag{5}
$$
by (4). There are $\exp(O(\log^{10}q))=\exp(o(s_0))$ pairs of instructions. The new sizes $s,t$ satisfy
$$
 s+t\le4s_0,\qquad st\ge(1-\zeta)s_0^2,\qquad
 \zeta=6\tau/d+24\xi=o(1/\log q),                                  \tag{6}
$$
and the signed sum is at least $(1-\zeta)s_0^2$. The second loss is bounded by $6\xi$ times the product before the second restriction.

Write $u=(s+t)/(2s_0)$. For a fixed pair of sets in (5), the same position bound and concavity give
$$
 \log\Pr[\text{at least }s,t\text{ hits}]
 \le -\lambda u s_0\log q + 2u s_0(1-\log u+O_\epsilon(\log\log q)).
                                                                    \tag{7}
$$
Indeed $s\log(L/s)+t\log(L/t)\le(s+t)\log(L/(us_0))$ and $L/s_0=1/\sqrt d$. Thus $u\ge1+(\log q)^{-1/2}$ is negligible for (1) and (2). To handle the remaining pairs put $h=(\log q)^{-1/2}$. Then (6) gives $s,t=(1+O(\sqrt h))s_0$ by the quadratic formula. Some signs give mean at least $1-O(h)$.

## 2. Ordered tuples on two fixed sets

The following counting lemma supplies the field distinction. Let $U,V$ have sizes at most $C_0\sqrt q$ for a fixed $C_0\ge1$. Give their labels fixed signs and set $K(x,y)=a_x b_y P(x,y)$. Consider separately ordered tuples of distinct row labels and distinct column labels of lengths $a,b=(1+o(1))s_0$, with mean $K$ at least $1-o(1)$. They may also be required to be disjoint across the two sides. Their number is at most
$$
 q^{(a+b)/2}\, \omega^{s_0}\exp(o(s_0)),\qquad
 \omega=\begin{cases}1/2& q\text{ prime},\\1&\text{otherwise}.\end{cases}    \tag{8}
$$
All terms tending to zero here are uniform for the stated bounds and any prescribed vanishing tolerance.

First, for sets $X,Y$ with $|X|,|Y|\le C_0\sqrt q$ and signed mean $1-o(1)$, we have
$$
                            |X||Y|\le(\omega+o(1))q .                \tag{9}
$$
For general odd fields this follows from $P^\top P=qI-\mathbf1\mathbf1^\top$. For primes, suppose the product were at least $(1/2+c)q$ on a subsequence. Both sides would have size comparable with $\sqrt q$. The finite signed row bound in the cited determinant proof gives squared signed mean at most $2\ell-\ell^2+o(1)$ along a further subsequence where $(q-1)/(2|X||Y|)\to\ell<1$. This is strictly below one. The bound permits overlaps, arbitrary signs and both prime classes.

Now let $X,Y$ instead denote independent labels with probability laws $\mu,\nu$ on $U,V$ and $\mathbb E K(X,Y)\ge1-\delta$ with $\delta=o(1)$. Write $H$ for Shannon entropy in nats. Then
$$
                         H(\mu)+H(\nu)\le\log(q\omega)+o(1).          \tag{10}
$$
To see this, put $\alpha=(\delta+1/\log q)^{1/4}$ and retain the labels whose mass is at least $\alpha/\sqrt q$. The discarded mass on each side is at most $C_0\alpha$. Denote the retained supports by $X_0,Y_0$. The sum of $1-K$ on $X_0\times Y_0$ is at most $\delta q/\alpha^2=o(q)$. Thus $|X_0||Y_0|\le(\omega+o(1))q$ by (9) if their product is comparable to $q$, and the same upper bound holds if it is smaller. For discarded row mass $e$,
$$
 H(\mu)\le \tfrac12\log q+
       (1-e)\log(|X_0|/\sqrt q)+e\log C_0+H_2(e),
$$
where $H_2$ is binary entropy. Use the analogous column inequality. For normalized sizes $A,B$ and $m=\min(1-e_1,1-e_2)$ use
$$
 (1-e_1)\log A+(1-e_2)\log B\le m\log(AB)+|e_1-e_2|\log C_0 .
$$
This proves (10).

For a nonempty family of all qualifying ordered tuples take its uniform distribution, with coordinate labels $X_i,Y_j$. Its entropy is the logarithm of the count. The coordinates are exchangeable within each side. By the mutual information chain rule, for $k=\lceil(\log q)^3\rceil<b$,
$$
 \sum_{j=0}^{k-1} I(X_1;Y_{j+1}\mid Y_1,\ldots,Y_j)\le H(X_1)\le\log q .
$$
Choose a $j$ with conditional information at most $\log(q)/k$ and write $Z=(Y_1,\ldots,Y_j)$. The mean total variation distance between the conditional pair law and the product of its two conditional marginals tends to zero. Explicitly, conditional mutual information is the average relative entropy $D(P_1\Vert P_2)$ between these laws. The inequality $-\log t\ge 1-t$ at $t=\sqrt{P_2/P_1}$ gives $D(P_1\Vert P_2)\ge\sum(\sqrt{P_1}-\sqrt{P_2})^2$. Cauchy on differences of squares bounds total variation by the square root of this entropy, and Jensen gives the claimed average. Exchangeability gives $\mathbb E K(X_1,Y_{j+1})=1-o(1)$. Thus at all but $o(1)$ mass of histories $Z$, the product of those marginals has mean $1-o(1)$ as well, by Markov applied to the nonnegative deficit. Apply (10) there. The other histories use the upper bound $\log q+2\log C_0$, giving
$$
 H(X_1\mid Z)+H(Y_{j+1}\mid Z)\le\log(q\omega)+o(1).
$$
By subadditivity the full entropy is at most $j\log q+aH(X_1\mid Z)+(b-j)H(Y_{j+1}\mid Z)$. Pair up the smaller number of coordinates and bound each remaining entropy by $\tfrac12\log q+\log C_0$. Since $j\log q=o(s_0)$ and $|a-b|=o(s_0)$, this proves (8).

## 3. Applying the counting lemma to the rare event

Each near-perfect rectangle after (7) has signs with signed mean at least $1-O(h)$. At most $O(h)$ of its rows have signed mean below $3/4$, and likewise for the columns, measured against the other entire side of this rectangle. Approximate the two unsigned row and column response functions against the other side's signs to error $1/8$ by two further signed seeds, using both whole sides. A row with signed mean at least $3/4$ lies in the set where the empirical response has magnitude at least $1/2$, and its sign is determined by that response. The same holds for columns. By (4) at threshold $3/8$ these two sets have sizes at most $C_0\sqrt q$ for a fixed $C_0$ depending only on $\epsilon$. This step avoids paying a factor two per vertex for sign choices.

Fix these two seeds as well as the two sets in (5). There are $\exp(o(s_0))$ choices. Retain all rows and columns with the indicated $3/4$ lower bound. Their mutual mean is $1-O(h)$ since the total nonnegative deficit can only decrease before renormalization. For **ordered** $s,t$-tuples choose the exceptional positions in $\exp(o(s_0))$ ways by the binomial bound. Their labels have at most
$$
 q^{(s+t-a-b)/2}\exp(O_\epsilon(hs_0\log\log q))
$$
choices, using (5), where $a,b$ denote the retained sizes. Apply (8) to the rest. Thus the number of qualifying ordered tuples, summed over these choices, is at most $q^{(s+t)/2}\omega^{s_0}\exp(o(s_0))$.

Choose the $s,t$ positions inside uniform ordered samples of $L$ sites on each side. Any ordered disjoint tuple occurs there with probability $1/(q)_{s+t}$, using the falling factorial. This is at most $q^{-s-t}\exp(o(1))$ since $2L=O(q^{1/4})$. Using the binomial factors as in (7) gives
$$
 \log\mathcal P_q\le -\lambda u s_0\log q+
      2u s_0(1-\log u)+s_0\log\omega+o(s_0)
$$
for the largest remaining contribution, with the polynomial number of size choices absorbed. As $u\ge\sqrt{1-\zeta}$ and $\zeta\log q=o(1)$ this proves the two upper estimates.

If $q$ is a square, choose exactly $s=\lceil s_0\rceil$ labels of each sample inside a fixed subfield of order $\sqrt q$, and all remaining labels outside. All nonzero subfield differences are squares, so padding by zeros proves the cut event. The probability of this subevent is
$$
 \binom Ls^2 \frac{(\sqrt q)_{2s}(q-\sqrt q)_{2L-2s}}{(q)_{2L}}.
$$
Since $s/L\to0$, $s^2/\sqrt q=o(1)$ and $L^2/q=o(1)$, taking logs and using Stirling gives $-\lambda s_0\log q+2s_0+o(s_0)$. This proves (2). All field-generic inputs including the shared-sign identities, arbitrary affine images, the complete character bound and pair correlations hold in this example. An argument valid without change over square fields cannot give a larger exponent order.

## 4. Inverse statement at the leading coefficient

Suppose (3) holds. Equations (6) and (7) force a contribution from $u=1+o(1)$ with probability at least $\exp(- (\lambda+o(1))s_0\log q)$. In detail, the number of possible sizes and seed choices is $\exp(o(s_0))$, so take a largest term. Its $s,t$ are $(1+o(1))s_0$ and the signed mean is $1-o(1)$. Repeat the final $3/4$ selection. This time the exceptional positions are only known to number $o(s_0)$, which suffices at the scale $s_0\log q$. Counting their labels from (5) costs $\exp(o(s_0\log q))$. Since $\log\binom Ls\binom Lt\le(\epsilon/200+o(1))s_0\log q$, some fixed pair of sign-labelled universes supports at least
$$
                       \exp((1-o(1))s_0\log q)
$$
ordered qualifying good tuples of lengths $a,b=(1+o(1))s_0$.

Use the conditioning in §2 on those ordered tuples, taking all orderings of the qualifying subrectangles. The entropy lower bound and subadditivity show
$H(X_1\mid Z)+H(Y_{j+1}\mid Z)\ge(1-o(1))\log q$. Each conditional entropy is at most $\tfrac12\log q+O(1)$ even pointwise in the history. Consequently there is a history with both marginal entropies at least $(1/2-o(1))\log q$ and with the independent product mean $1-o(1)$. This follows by applying Markov to the two entropy deficits from $\log(C_0\sqrt q)$ and the independent product deficit.

In each marginal discard atoms of probability above $q^{-1/2+\nu}$ for a sufficiently slowly vanishing $\nu>0$. Their total mass is $o(1)$. Indeed if it is $b'$, then the entropy is at most $\log 2+b'(1/2-\nu)\log q+(1-b')\log(C_0\sqrt q)$. After renormalization both laws have maximum mass at most $q^{-1/2+o(1)}$. A law with atom bound $1/k$ is a convex combination of uniform $k$-sets. At an extreme point two partially filled coordinates could exchange mass and integrality of the total precludes just one partially filled coordinate. Thus some pair of uniform sets of sizes $q^{1/2-o(1)}$ has signed mean $1-o(1)$. Pick the larger sign class on each side, losing at most a factor four in the deficit. If the sets overlap, randomly color sites red or blue and retain red rows and blue columns. Each size is at least a third of its original with probability tending to one and the sum of deficits can only decrease. This gives disjoint witnesses with unweighted absolute mean $1-o(1)$.

Conversely let such disjoint witnesses $U,V$ be given, with fixed orientation and deficit $\delta=o(1)$. They may be thinned to at most $\lfloor\sqrt q\rfloor$ labels each by averaging. Choose $s=\lceil s_0(1+2\sqrt\delta)\rceil$. Uniform independent $s$-subsets of $U,V$ have deficit at most $\sqrt\delta$ with probability $1-o(1)$ by Markov, with the zero-deficit case automatic. Their signed sum then reaches $dL^2$. Count the event that both samples take exactly those sizes in their respective witnesses and all remaining positions outside $U\cup V$. The same calculation as in (2), using $(|U|)_s(|V|)_s$ in place of $(\sqrt q)_{2s}$, gives the lower bound (3).

## 5. Equality through the second term

Fix $0<\epsilon\le1/4$ and any sequence of odd field orders $q\to\infty$.
Keep $L,d,s_0,\lambda,\mathcal P_q$ as above and put $\omega=1/2$ for primes
and $\omega=1$ otherwise. Then
$$
 \log\mathcal P_q=-\lambda s_0\log q+(2+\log\omega+o(1))s_0             \tag{11}
$$
holds if and only if there are sets $X,Y$ in those fields with fixed vertex
signs on each side, possibly overlapping, such that for some constant $C$
independent of $q$,
$$
 |X|,|Y|\le C\sqrt q,\qquad |X||Y|=(\omega+o(1))q,\qquad
 \delta=\frac{1}{|X||Y|}\sum_{x\in X,y\in Y}(1-K(x,y))=o(1/\log q),   \tag{12}
$$
where $K(x,y)=a_x b_y\chi(x-y)$ and $a_x,b_y\in\{\pm1\}$.
In particular the condition on the witnesses is independent of $\epsilon$.
Equality at any one fixed exponent in this range implies equality at every
fixed exponent in the range along the same sequence. For primes the
criterion leaves existence of the required signed witnesses unresolved.
Passing to majority sign classes as in §4 could lose a constant in the area.

**Necessity.** Write $T=\log q$ and assume (11). Use the restrictions in
§§1 and 3. The contributions from initial total size above $4s_0$ and from
$u\ge 1+T^{-1/2}$ are negligible compared with (11), by the first count
and (7). For each remaining choice of seeds, lengths $s,t$ and exceptional
positions, let $a,b$ be the good lengths. Use the fixed signs from the final
seeds. Let $F$ count **all** ordered disjoint good tuples in these signed
universes with total deficit at most
$$
 D=st-(1-\zeta)s_0^2.
$$
Every good tuple we need satisfies this bound since deleting entries cannot
increase the sum of $1-K$. This larger family is invariant under separate
permutations of the two tuples. We have $a,b=(1+o(1))s_0$ and
$0\le D=O(T^{-1/2}s_0^2)$ for contributing choices.

There are $\exp(o(s_0))$ choices before counting the exceptional labels and
the sample positions of the $s,t$ hits. As in §3 those labels cost at most
$q^{(s+t-a-b)/2}\exp(o(s_0))$. Bounding the two binomial factors for the
hit positions by concavity, a largest contribution therefore gives
$$
 \log\mathcal P_q\le -\lambda u s_0T+2u s_0(1-\log u)
            +\log F-\tfrac12(a+b)T+o(s_0).
$$
By (8), $\log F-\tfrac12(a+b)T\le s_0\log\omega+o(s_0)$.
Since $u(1-\log u)\le1$, comparison with (11) forces
$(u-1)T\le o(1)$. The reverse bound follows from
$u\ge\sqrt{1-\zeta}$ and $\zeta T=o(1)$. Thus $st\le u^2s_0^2$ yields
$$
 D/(ab)=o(1/T),\qquad
 \log F\ge\tfrac12(a+b)T+s_0\log\omega-o(s_0).                    \tag{13}
$$

Condition the uniform distribution on these $F$ tuples as in §2, now with
$k=\lceil T^5\rceil<b$. There is $j<k$ such that for the history
$Z=(Y_1,\ldots,Y_j)$ the mean total variation distance between the joint
law of $X_1,Y_{j+1}$ given $Z$ and the product of its conditional marginals
is at most $\sqrt{T/k}=O(T^{-2})$. By exchangeability and (13), the
expected deficit for the independent product is at most
$D/(ab)+2\sqrt{T/k}=o(1/T)$.

Put $H_*=H(X_1\mid Z)+H(Y_{j+1}\mid Z)$,
$m=\min(a,b-j)$ and $\ell=|a-(b-j)|$. Subadditivity and the universe
size bound $C_0\sqrt q$ give
$$
 \log F-\tfrac12(a+b)T
 \le \tfrac12 jT +m(H_*-T)+\ell\log C_0 .
$$
Here $jT=O(T^6)=o(s_0)$, $m=(1+o(1))s_0$, and
$\ell\le |a-b|+j=o(s_0)$. The subtraction has cancelled the entire
$\ell T/2$ term, so no stronger balance of the lengths is needed.
By (13), $H_*\ge T+\log\omega-o(1)$. Markov gives histories of total
probability $1-o(1)$ on which the product deficit is uniformly $o(1/T)$.
On every history the entropy sum minus $T$ is at most $2\log C_0$.
Consequently some such good history has marginal laws $\mu,\nu$ with
$H(\mu)+H(\nu)\ge T+\log\omega-o(1)$.

Write $\delta'$ for this product deficit and
$\alpha=(T\delta'+1/T)^{1/4}$. Take $X,Y$ to be the sets of atoms of
mass at least $\alpha/\sqrt q$ in the respective marginals. Their discarded
masses $e_1,e_2$ are at most $C_0\alpha=o(1)$. With
$\theta=\min(1-e_1,1-e_2)$ the entropy split in §2 gives
$$
 \log\omega-o(1)\le H(\mu)+H(\nu)-T
 \le \theta\log(|X||Y|/q)+o(1).
$$
Indeed the extra term from using the smaller coefficient is bounded above
by $|e_1-e_2|\log C_0$. Hence $|X||Y|\ge(\omega-o(1))q$.
The sum of deficits on $X\times Y$ is at most $\delta' q/\alpha^2=o(q/T)$.
The mean deficit is therefore $o(1/T)$ and (9) gives the matching upper
bound on the area. This proves (12).

**Sufficiency.** Assume (12). Put $T=\log q$, $r=\sqrt{\delta/T}$ and
$s=\lceil s_0(1+r)\rceil$. Thus $rT=o(1)$ and
$(s-s_0)T=o(s_0)$. Take independent uniform ordered samples of length $s$
without replacement from $X,Y$. Their mean deficit has expectation
$\delta$, so it is at most $r$ with probability $1-o(1)$ by Markov
when $\delta>0$, and surely when $\delta=0$. Since both sizes are comparable
with $\sqrt q$, the probability of any collision across the sides is at most
$s^2/\min(|X|,|Y|)=o(1)$, using $2\epsilon-\epsilon/200<1/2$.
For large $q$ we have $s^2(1-r)\ge s_0^2=dL^2$.

Count pairs of samples with these good disjoint tuples and all remaining
labels outside $X\cup Y$. The positions occupied inside the union are then
unique. Padding by zeros gives
$$
 \mathcal P_q\ge (1-o(1))\binom Ls^2
 \frac{(|X|)_s(|Y|)_s(q-|X\cup Y|)_{2L-2s}}{(q)_{2L}} .
$$
The logarithm of the falling factorial ratio equals
$-sT+s\log\omega+o(s_0)$, using $s^2/\sqrt q=o(1)$ and
$L/\sqrt q+L^2/q=o(1)$. Stirling and $s/L=o(1)$ give
$2\log\binom Ls=2s_0(1+\log(L/s_0))+o(s_0)$.
As $2\log(L/s_0)=(1-\lambda)T$, this is the lower bound in (11).
The upper bound is the count in §3.

## Finite estimate used in the truncation

[PaleyCoreArea.lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCoreArea.lean)
checks the discarded mass, the conversion of the weighted deficit to a
deficit on two level sets, and a quantitative area bound. If each retained
atom has mass at least $r$ and the weighted deficit is at most $D$, then
for the resulting sizes $a,b$ and signed sum $S$ we have $r^2(ab-S)\le D$.
Write $d_0=(p-1)/2$. When $ab>d_0+a$ choose
$x=\lfloor(ab-d_0-a)/(2b)\rfloor$. If $x=0$ the bound below is immediate.
Otherwise $1\le x<a/2$, so $(a-z-2x)^2\le(a-2x)^2$ for $z=0,1$.
The finite signed row estimate and Cauchy give
$$
 S^2\le b^2(a-2x)^2+4bx(d_0+a-2x).
$$
Completing the square with $0\le ab-d_0-a-2bx\le2b$ gives
$$
 r^2(ab-d_0-a)^2\le 2abD+(2br)^2.
$$
This gives the prime area bound used in the entropy proof directly when
$a,b=O(\sqrt p)$, $r=\alpha/\sqrt p$ and $D/\alpha^2=o(1)$.
The determinant estimate is an explicit hypothesis of this Lean calculation.
The seed selection and entropy arguments are written proofs. For tails
farther from equality see the [inclusion cost estimate](paley-inclusion-cost.md).

## Exact finite checks

Run `python3 -B scripts/probes/probe_paley_sharp_tail.py` from the repository root. The replay checked 1,511 signed determinant inequalities, 128 exchangeable conditional-entropy computations on 9,504 ordered tuples, 128 weighted truncations and 1,254 square-field probability formulas. It checks entropy comparisons by exponentiating the sample count times the entropy, using exact integer products of multiplicities. These finite checks do not verify the asymptotic estimates or the general determinant proof.
