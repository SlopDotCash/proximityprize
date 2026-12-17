# Disjoint Paley selectors and a count of exceptional sets

These are written finite and asymptotic estimates with a small exact replay. The first reduction retains nearly all the discrepancy and permits a **fixed list of selector instructions** before the sign word is specified. The labels chosen by the instructions still depend on that word. The second result bounds the number of exceptional sets even when the other side and both weights are chosen adversarially.

Write $P(x,y)=\chi(x-y)$ on the odd prime field, with $\chi(0)=0$. Fix $0<\epsilon<1$ and assume $M,N\ge p^\epsilon$. Put
$$
 \tau=p^{-\epsilon/100},\qquad L=\lceil8\tau^{-2}\log(2p)\rceil .
$$
Take $p$ sufficiently large depending on $\epsilon$. All row and column sets below are ordinary subsets. A tie always uses increasing integer representatives.

## A catalogue retaining the bias

Let $A,B$ be disjoint of sizes $M,N$ and let $\delta=|\mathbb E_{A,B} P|$. Some output of the following deterministic catalogue has absolute mean at least $\delta-10\tau$. All outputs are disjoint. The instructions consist of one field element $t$, an orientation $\sigma\in\{1,-1\}$, sizes $m,n$ within $\tau M,\tau N$ of $M/2,N/2$ respectively, and two nonempty ordered seeds of at most $L$ labels each. Repeated labels are allowed.

1. Use the two sides $U_t=\{x:P(x,t)=1\}$ and $V_t=\{y:P(y,t)=-1\}$. Reject inadmissible sizes or seeds.
2. Read a column seed $C$ from $V_t$. Take the $m$ highest-scoring rows of $U_t$, with score $\sigma\mathbb E_{c\in C}P(x,c)$. Denote the result by $A_*$.
3. Read a row seed $R$ from $A_*$. Take the $n$ highest-scoring columns in $V_t$ for $\sigma\mathbb E_{r\in R}P(r,y)$, **requiring** that every distinct label of $C$ be retained, and call this $B_*$.

Both seeds occur in the final rectangle. The catalogue includes both orientations. For the extracted witness take the orientation of the input sum throughout both replacements. At fixed $M,N$ the number of instructions is at most $2p^3(L+1)^2p^{2L}$. Proving power cancellation on these outputs for each fixed $\epsilon$ would suffice for unrestricted disjoint-set cancellation. The converse holds after decreasing $\epsilon$ to accommodate the factor-two change in sizes.

This criterion covers the overlapping formulation as well. Suppose a power saving holds on disjoint sets at every positive size exponent. Independently color each field element red or blue with equal probability and retain red rows and blue columns. Every distinct pair survives with probability $1/4$, and the omitted diagonal contributes zero because $P(x,x)=0$. Hence the original signed sum is four times the expected restricted sum. When both surviving sizes are at least $p^{\epsilon/2}$, use the disjoint saving there. Otherwise the restricted sum is at most $MN p^{-\epsilon/2}$ in absolute value. This argument only needs the disjoint conclusion for the same prime classes as the overlapping question.

### The common pivot

Choose the orientation making the original sum positive or zero. For uniform $t$ and $x\ne y$,
$$
 \Pr(x\in U_t,y\in V_t)=\frac{p-1+P(y,x)-P(x,y)}{4p}.
$$
This follows by expanding $(1+P(x,t))(1-P(y,t))$, using $\sum_t P(x,t)P(y,t)=-1$, and subtracting both punctures. The correlation identity follows by the bijection $t\mapsto(x-t)/(y-t)$ off $y$, whose range omits only one. Each half has inclusion probability $(p-1)/(2p)$. For two distinct labels in the same sign-$e$ half the joint probability is $(p-3-e(P(x,y)+P(y,x)))/(4p)$ by the same expansion, at most $(p+1)/(4p)$. Consequently $|A\cap U_t|$ has variance at most $M$ and likewise for $B\cap V_t$. The probability that either cardinality misses its target interval is at most $8/(\tau^2\min(M,N))$ by Chebyshev.

The expected oriented sum on the two half sets divided by $MN$ is at least $(\delta-3/p)/4$. Discarding all bad choices costs at most their probability. Some good choice therefore has relative mean at least $\delta-5\tau$ for large $p$, since the product of its sizes is at most $MN(1/2+\tau)^2$ and $1/(\tau^2\min(M,N))=o(\tau)$. For a nonpositive lower bound on the sum one can simply use the trivial conclusion for the absolute bias.

### Two separate replacements

Sample $L$ columns independently with replacement from the retained columns. For each row the probability of a deviation greater than $\tau$ from its original average is at most $2\exp(-L\tau^2/2)$ by Hoeffding. The union bound over the entire field is less than one. Fix a seed with uniform error at most $\tau$. The best $m$ rows for these scores lose at most $2\tau$ on the retained columns. Now sample independently from the **new rows** and reverse the argument. Requiring the original column seed to remain admissible costs nothing extra, since the old retained columns are a feasible competitor. Thus the final oriented mean loses at most another $2\tau$.

The seeds do not need to describe the original rectangle. In particular the first seed approximates the old column averages, and there is no assertion that it approximates the new ones.

## Counting sets with an arbitrary adaptive partner

For $M,N\ge p^\epsilon$ define the weighted cut and normalized operator norm
$$
 C(A,B)=\max_{|u_x|,|v_y|\le1}
 \frac{|\sum_{A,B}u_x P(x,y)v_y|}{MN},\qquad
 D(A,B)=\frac{\|P_{A,B}\|_{\rm op}}{\sqrt{MN}}.
$$
Here $C$ uses real weights. The spectral bound permits arbitrary complex weights as well, since the norm is attained by real singular vectors.

For any $12\tau\le d\le1$, if $B$ is a uniform $N$-set, then
$$
 \Pr[\exists A,\ |A|\ge p^\epsilon,\ C(A,B)\ge d]
       \le p^{-dN/5},\qquad
 \Pr[\exists A,\ |A|\ge p^\epsilon,\ D(A,B)\ge d]
       \le p^{-d^2N/10}.                                          \tag{1}
$$
Overlap is allowed. If $A,B$ are uniform independent sets of the specified sizes, or uniform disjoint sets when those exist, then
$$
 \Pr[C(A,B)\ge d]\le p^{-\sqrt{dMN}/2},\qquad
 \Pr[D(A,B)\ge d]\le p^{-2d\sqrt{MN}/5}.                          \tag{2}
$$
The gain in (2) comes from retaining a rectangle with a lower bound on its area.

### Uniform threshold sets from signed seeds

For real weights $w_y$ consider any response $h(x)=\sum_y w_y P(x,y)$ with $\|w\|_1\le1$ and $\|w\|_2\le N^{-1/2}$. Both the cut and the singular-vector normalizations obey these bounds. Use the same notation for the transposed kernel. Choose a signed label $y$ with probability $|w_y|$, sign $\mathrm{sgn}(w_y)$, and a null label for the remaining probability. As above, some $L$ draws give a signed average $h_*$ with uniform error at most $\tau$. Define $S=\{x:|h_*(x)|\ge2\tau\}$. It contains every point with $|h|\ge3\tau$ and lies inside $\{|h|\ge\tau\}$.

Put $r=\lceil1/\epsilon\rceil$. The [univariate Weil bound, Theorem A.1](https://link.springer.com/article/10.1007/s40879-021-00521-5) gives
$$
 \sum_x |h(x)|^{2r}\le (2r-1)!!\, p N^{-r}+(2r-1)\sqrt p .
$$
Indeed a tuple with any odd multiplicity gives a nonsquare polynomial of degree $2r$, and the sum of absolute coefficients of all terms is at most one. The even tuples are covered by pairings and each pairing costs at most $\|w\|_2^{2r}$. Thus $|S|\le p^{11/20}$ for all sufficiently large $p$, since $2r\epsilon/100\le 1/25$. The larger moment is applied to the **original** weights. The short empirical seed need not have small second moment.

Use as a catalogue all signed seeds, dropping any whose threshold sets are larger than this cap. There are at most $(2p+1)^L$ sets for each direction. This catalogue is independent of $A,B$ and their weights.

### Retaining the area

For the real cut fix maximizing weights. Use $w_y=v_y/N$ in the column-to-row construction. Restrict to surviving rows $A\cap S$, losing at most $3\tau MN$ from the sum. Next use $w_x=u_x\mathbf 1_{x\in A\cap S}/M$ for the row-to-column construction, losing at most another $3\tau MN$. All weights are extended by zero off their original supports. If $s,t$ are the final cardinalities, every entry is bounded by one, hence
$$
                      st\ge(d-6\tau)MN\ge d MN/2.
$$
For the operator norm take real unit singular vectors and use $w_y=v_y/\sqrt N$, then $w_x=u_x\mathbf1_{x\in A\cap S}/\sqrt M$. Cauchy gives losses at most $3\tau\sqrt{MN}$ in each step and an upper bound $\sqrt{st}$ on the surviving bilinear sum. Thus
$$
                       st\ge (d-6\tau)^2MN\ge d^2MN/4.
$$
In both constructions the second response is computed on the retained rows. Evaluating both responses on the original rectangle would give no such area bound by this argument.

### Probability costs

Each retained fraction is at least $36\tau^2$ since $d\ge12\tau$. For a fixed catalogue set of at most $p^{11/20}$ points the probability that a uniform $N$-set has at least $t$ hits in it is at most
$$
 {N\choose t}p^{-9t/20}\le (e p^{-9/20}/(36\tau^2))^t\le p^{-0.43t}
$$
for $t\ge36\tau^2N$. This follows by sampling in order without replacement. For (1) use only the column catalogue and the lower bound on $t$. In the independent case of (2), multiply the probabilities for the two fixed catalogue sets. In the disjoint case, $P^\top P=pI-\mathbf1\mathbf1^\top$ gives $MN\le p/d^2$ whenever either event is possible. Thus both sizes are $o(p)$ and the probability of disjointness for independent sets is at least $\exp(-4MN/p)$, by multiplying $1-M/(p-i)$ for $0\le i<N$. Conditioning can therefore cost at most $\exp(4/d^2)$.

Union over the seeds and the possible sizes costs $\exp(O(\tau^{-2}\log^2 p))$, negligible compared with $p^{0.03\min(s,t)}$ since $\min(s,t)\ge36\tau^2p^\epsilon$. This absorbs the disjointness penalty too. Keeping $0.4$ in place of $0.43$ gives (1) and (2) since $s+t\ge2\sqrt{st}$.

## Remaining adaptive dependence

The selector instructions are short, but evaluating them still reads the sign word. Even a fixed instruction can produce a highly exceptional row set when the word varies. In the cyclic model take a single seed at column zero, so that the score of a row $x$ equals $f(x)$. For an arbitrary prescribed $M$-subset of the nonzero labels choose $f$ positive exactly there. The top-$M$ selector now returns precisely that set. This example tests the dependence of the selector on a free word and makes no claim that this word has Paley correlations. A concentration theorem for a fixed menu of independent row samples therefore cannot be substituted for a bound on these directions. A uniform solution must still control the actual seeded outputs or use a different argument.

Even exact complete sign correlations and shared-row consistency alone do not fix the labels selected by an instruction. For each $p$ fix pivot $0$, a single column $c$ with $P(c,0)=-1$ and positive orientation. Among original labels with $P(x,0)=1$, each sign of $P(x,c)$ occurs at least $(p-5)/4$ times. This uses the same two-column count, with exact same-sign formula $(p-3-e(P(0,c)+P(c,0)))/4$ for sign $e$. Take the first $b=\lfloor(p-5)/4\rfloor$ nonpivot, nonseed slots in the fixed tie order, and prescribe any $m$-subset of these slots. Simultaneously relabel both axes by a permutation fixing $0,c$, sending that subset to positive-scoring rows in $U_0$ and the other early slots to negative-scoring rows there. The top $m$ output with column seed $c$ is exactly the prescribed subset. Permutation preserves every full pair correlation and every shared-row sign identity. It generally loses field translation in the original coordinates. Thus this test of a word-independent row menu does not rule out an argument using the actual arithmetic labeling.

The [rare-event converse](paley-rare-tail.md) describes the improvement
in the probability exponent that would suffice for unrestricted sets.

## Checks

Run `python3 -B scripts/probes/probe_paley_seed_catalogue.py` for 5,065 pivot pairs, 188 prescribed relabeled outputs, 1,040 two-step replacements, 4,160 weighted complete moment inequalities and 2,080 surviving area checks on 13 odd primes. The replacements use 517 positive and 523 negative orientations. The replay also checks 10,400 red-blue colorings of overlapping inputs. In the area checks it uses real rational weights and direct thresholding at auxiliary rational $\tau$ between $1/1000$ and $6/1000$, where the input response threshold $d\ge12\tau$ has 393 nonvacuous cut cases and 668 nonvacuous spectral cases. The spectral tests use the observed bilinear ratio for the supplied vectors without computing optimal singular vectors. These are exact finite checks of the formulas and tie handling. The auxiliary thresholds are separate from the asymptotic choice of $\tau$, and these experiments do not establish the probability estimates.
