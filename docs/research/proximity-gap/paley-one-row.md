# One internal row on one prescribed domain

The full prime-field Paley discrepancy conjecture has a test involving one set size, inside a single prescribed interval. The inputs can instead all be chosen from the nonzero squares. There is no external partner or sign vector to choose. It asks for a row at an original point of the set.

The [one-sided refinement](paley-one-sided.md) removes the second inequality in (1) and permits certain exclusions of subsets.

For odd primes write $K(x,y)=\chi(x+y)$, with $\chi(0)=0$. The following statements are equivalent.

1. For each $\epsilon>0$ some $\delta>0$ gives relative discrepancy at most $p^{-\delta}$ on all pairs of subsets of size at least $p^\epsilon$, for all sufficiently large primes.
2. For arbitrarily small fixed $0<\beta<1/3$ there is $\gamma>0$ such that, for every sufficiently large prime, with
   $$
      n=\lceil p^\beta\rceil,\qquad U=\{1,\ldots,\lceil p^{1-\beta}\rceil\},
      \qquad L=\lfloor np^{-\gamma}\rfloor,
   $$
   **every** $n$-element $W\subseteq U$ satisfies
   $$
      \min_{x\in W}\sum_{y\in W}K(x,y)\le L,\qquad
      \max_{x\in W}\sum_{y\in W}K(x,y)\ge-L.                            \tag{1}
   $$
   The witnesses may be different.
3. As in 2, but one may choose **any one** $U$ per prime with $U\cap(-U)=\varnothing$ and $|U|\ge p^{1-\beta}$. One may also require a **single** row witnessing both bounds.

For instance there are at least $(p-1)/4$ nonzero squares after taking at most one element from each opposite pair. In that domain $K(x,y)=\chi(1+y/x)$. For the interval in 2 all sums are ordinary positive integers below $p$ once $p$ is large enough. The conjecture is still open. The purpose of the test is to isolate a possible proof using these special choices of the domain.

## The deterministic exchange

Here is the reason one cardinality suffices. Suppose (1) holds on $U$ at a fixed size $n\ge1$ and threshold $L\ge0$. Write $Q(T)=\sum_{x,y\in T}K(x,y)$, $t=|T|$ and $h=(L+2)/n$. Then
$$
                       |Q(T)|\le h t^2+nt \quad(T\subseteq U).        \tag{2}
$$
In fact this works for any symmetric kernel with values in $[-1,1]$.

First prove the upper bound by induction on $t$. It is trivial for $t<n$. Choose an $n$-subset $W\subseteq T$ maximizing $Q(W)$, and choose $x\in W$ with row sum at most $L$. For $y\in T\setminus W$, write $R_W(y)=\sum_{z\in W}K(y,z)$. Replacing $x$ by $y$ changes $Q$ by
$$
          2R_W(y)-2R_W(x)-2K(y,x)+K(x,x)+K(y,y)\le0.
$$
Hence **every** such $y$ has $R_W(y)\le L+2$. Remove $W$ as a block and apply induction to the remainder. The resulting estimate is
$$
 Q(T)\le h(t-n)^2+n(t-n)+n^2+2(t-n)(L+2)
         =h t^2+nt-hn^2 .
$$
For the lower bound apply the same argument to $-K$. The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOneRow.lean) checks the one-sided step for integer kernels in `exchange` and `one_row`.

## Moving both sides into the same domain

Let $S(X,Y)=\sum_{x\in X,y\in Y}K(x,y)$. By symmetry, even if the sets overlap,
$$
 2 S(X,Y)=Q(X\cup Y)-Q(X\setminus Y)-Q(Y\setminus X)+Q(X\cap Y).
$$
For $X,Y\subseteq U$ of sizes $a,b$, the four cardinalities have sum at most $2(a+b)$ and sum of squares at most $3(a^2+b^2)$. For the latter, write $c=|X\cap Y|$ and expand to obtain $2(a^2+b^2)+2ab-4c(a+b-c)$. Thus
$$
        |S(X,Y)|\le \tfrac32 h(a^2+b^2)+n(a+b).                       \tag{3}
$$

Now $X,Y$ can be arbitrary sets of equal size $M$. For each $a\ne0,t\in\mathbb F_p$ put
$$
         X_{a,t}=(aX+t)\cap U,\qquad Y_{a,t}=(aY-t)\cap U,\qquad u=|U|.
$$
There is an exact averaging identity
$$
             \sum_{a\ne0,t}\chi(a) S(X_{a,t},Y_{a,t})=u^2 S(X,Y).      \tag{4}
$$
Indeed each original pair with $x+y\ne0$ reaches each prescribed $(v,w)\in U^2$ once, at $a=(v+w)/(x+y)\ne0$, $t=v-ax$. The sign $\chi(a)$ restores the original entry. Opposite inputs contribute zero. The Lean theorem `chart_entry` verifies the identity per input pair, allowing $a=0$ as well since its contribution vanishes.

The first two **unnormalized** occupancy moments on either side are
$$
  \sum_{a\ne0,t}|X_{a,t}|=(p-1)Mu,\qquad
  \sum_{a\ne0,t}|X_{a,t}|^2=(p-1)Mu+M(M-1)u(u-1).
$$
For the second, count the diagonal separately and use sharp two-transitivity on ordered distinct pairs. Apply (3) inside (4), divide by $u^2 M^2$, and reflect the second input to get the usual difference kernel. Sampling the larger side down to the smaller size preserves the expected signed mean. For any nonempty $A,B$ with $M=\min(|A|,|B|)$ we have proved
$$
 \boxed{
 \frac{|\sum_{x\in A,y\in B}\chi(x-y)|}{|A|\,|B|}
            \le 3h+(3h+2n)\frac{p}{Mu}.}                             \tag{5}
$$

Take $0<2\beta<\epsilon$. Then $M\ge p^\epsilon$ and $u\ge p^{1-\beta}$ give a saving for every $\delta<\min(\gamma,\beta,\epsilon-2\beta)$, proving sufficiency. Conversely, assume discrepancy at exponent $\beta/2$. If no row witnesses both bounds, at least half the rows have the same sign and magnitude greater than $L$. Their rectangle against $-W$ contradicts the asserted power saving for any sufficiently small $\gamma>0$. This proves necessity, even for the single-witness version on every admissible domain.

## A target in the split polynomial algebra

Choose $U$ from the squares as above. Each $W$ corresponds to a monic degree-$n$ divisor $P$ of $X^{(p-1)/2}-1$ with roots in $U$. Put $d=(p-1)/2$ and
$$
      F_P(X)=\operatorname{Tr}_{\mathbb F_p[Y]/(P(Y))\,/\,\mathbb F_p}
                            ((X+Y)^d).
$$
Extend the trace coefficientwise. Since the algebra is split and reduced, $F_P(X)=\sum_{y\in W}(X+y)^d$. At $x\in W$ this is the integer row sum modulo $p$ by Euler's criterion. For $n<p/2$ we recover it uniquely as a centered residue. The sum has parity $n$, since no two elements are opposites. The single-witness version is precisely
$$
       \operatorname{Res}_X\left(P,\prod_{\substack{|j|\le L\\j\equiv n\bmod2}}
                                       (F_P-j)\right)=0.               \tag{6}
$$
At the interval choice in 2 one uses the same test without imposing the divisor condition. Lean verifies the exchange and chart steps. The polarization, occupancy calculation, asymptotic equivalence and resultant formulation are written arguments. An [exact verifier](../../../scripts/probes/probe_paley_one_row.py) checks the finite identities.

## Why a threshold detector alone fails

One idea is to interpolate the carry of a large multiplication. Let $2\le m\le d$, $L=\lfloor d/m\rfloor$, and $[z]$ denote the centered representative of a field element. At every field point let
$$
        q_t=(m[F_P(t)]-[m F_P(t)])/p\in\mathbb Z.
$$
It vanishes precisely on the rows of magnitude at most $L$. Could the polynomial representing $1-q_t^2$ be so low in degree that having very few exceptions forces it to be constant? In the relevant regime it has the **maximum** degree whenever there is even one exception.

Indeed the exact two-point identity gives $\sum_t [F_P(t)]^2=n(p-n)$ since $n\le d$. Rounding gives $|q_t|\le2m|[F_P(t)]|/p$. Thus $E=\sum_t q_t^2\le4m^2 n(p-n)/p^2$, which is $o(p)$ for $m=\lfloor p^{1-\beta+\gamma}\rfloor$ and $0<2\gamma<\beta$. The unique degree-at-most-$p-1$ representative of $1-q_t^2$ has leading coefficient at degree $p-1$ equal to $-\sum_t(1-q_t^2)=E\bmod p$. If $0<E<p$, its degree is exactly $p-1$. In fact $W$ consisting of squares already gives a large response at zero. This defeats the proposed degree argument even though zero is outside $W$. What (6) needs is a small response **at some root of $P$**.
