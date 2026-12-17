# One fixed-size set and a single bit of each cubic sum

Let $p$ be an odd prime and $S_{ij}=\chi(i-j)$ with $S_{ii}=0$.
For distinct labels set
$$
 R_{ijk}=\left(p-3+\sum_{x\in\mathbb F_p} S_{xi}S_{xj}S_{xk}\right)\bmod 8.
$$
Give repeated triples score zero. Otherwise give the triple the score
$$
 Z_{ijk}=\begin{cases}
  2\mathbf1_{R_{ijk}=4}-1 & (p\equiv1\pmod4),\\
  1-4\mathbf1_{R_{ijk}=0} & (p\equiv3\pmod4).
 \end{cases}
$$
By the [integer cubic congruences](paley-distinct-tournament.md) the first
score is the majority of the three signs. The second is minus three on
directed cycles and one on transitive triples. Both are symmetric in all
three labels. Write $D(U)=\sum_{i,j,k\in U}Z_{ijk}$, counting ordered
triples. No row selection, clique decoding or additional triple labels
are required.

## What passes Lean

Write $S(A,B)$ for the sum of $S_{ij}$ on $A\times B$. The [score](../../../ArkLib/Research/ProximityGap/Frontier/PaleyResidueWitness.lean)
uses the complete cubic sum over the field. The graph [identity (3) and
gain](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGraphGain.lean)
and the tournament [identity (4)](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTournamentSum.lean)
have Lean proofs. The following finite implications are verified for
arbitrary overlapping $A,B$. Put $N=|A|+|B|$ and fix $K\ge0$.

* [Graph primes](../../../ArkLib/Research/ProximityGap/Frontier/PaleyGraphTransfer.lean).
  If $|D(U)|\le K|U|^2$ on all subsets of $A\cup B$, then
  $|S(A,B)|\le (K+3)N$.
* [Tournament primes](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTournamentTransfer.lean).
  If $D(U)\le K|U|^2$ on all such subsets, then
  $|S(A,B)|^2\le4(K+1)N^3$. The proof only uses $A$ and $A\cup B$.

For $|A|=|B|=m$ the missing estimate is a uniform bound on $K/m$
saving a power of $p$ for $m\ge p^\beta$. For example if the normalized
statistic is at most $\epsilon$ on sizes from $L$ to $2m$, choose
$K=\max(L,2m\epsilon)$. The bound for smaller sets follows from
$|Z|\le1$ in the graph case and $Z\le1$ in the tournament case.
This gives absolute mean at most $2(K+3)/m$ or at most
$\sqrt{32(K+1)/m}$ respectively. The [fixed-size argument](paley-fixed-size.md) now has Lean proofs of
a graph bound with factor 12 and the tournament bound in (1) at $L=m$,
both using just the positive tail. The other constants and reverse
estimates below are written arguments.

## Bounds in both directions

Put $(n)_3=n(n-1)(n-2)$ and
$$
 S(A,B)=\sum_{i\in A,j\in B} S_{ij},\qquad
 \rho_m=\max_{|A|,|B|\ge m}\frac{|S(A,B)|}{|A||B|}.
$$
The sets may overlap. For $4\le L\le p$ define the **single-size** statistic
$$
 \Delta_L=\begin{cases}
  \max_{|U|=L}|D(U)|/(L)_3 & (p\equiv1\pmod4),\\
  \max_{|U|=L}\max(0,D(U))/(L)_3 & (p\equiv3\pmod4).
 \end{cases}
$$
Only a deficit in the frequency of directed cycles needs control in the
second case. The following are finite written deductions. For $L\le m\le p$,
$$
 \begin{array}{ll}
 p\equiv1\pmod4:&
 \displaystyle\rho_m\le(3+4/m)\Delta_L+2(L-1)/m,\\[2mm]
 p\equiv3\pmod4:&
 \displaystyle\rho_m\le\tfrac52\sqrt{\Delta_L/3+1/m}.
 \end{array}                                                     \tag{1}
$$
For $1\le k\le L$ one has
$$
 \begin{array}{ll}
 p\equiv1\pmod4:&
 \displaystyle\Delta_L\le
 \left(\frac{2L}{L-1}+\frac{L-1}{L-2}\right)\rho_k+
 \frac{k-1}{L-2},\\[2mm]
 p\equiv3\pmod4:&
 \displaystyle\Delta_L\le
 \frac{3L^2}{(L-1)(L-2)}\left(\rho_k^2+\frac{2(k-1)}L\right).
 \end{array}                                                     \tag{2}
$$
For graph primes and $p\ge4L$, a separate argument below gives
$\rho_L\le60\Delta_L$ with no additive error.

Thus the arbitrary-set Paley conjecture is equivalent to a power saving
for $\Delta_{\lceil p^\beta\rceil}$ at arbitrarily small fixed positive
$\beta$. In (1) choose $\beta$ below the target rectangle exponent.
In (2) take $k=\lceil p^{\beta/2}\rceil$. All constants are independent
of the prime. The required saving on $\Delta_L$ remains open.

Two sampling facts will be used. The maximum defining $\rho_m$ is already
attained on two $m$-sets, by independently sampling that many labels on
each side. Also any $U$ of size $n\ge L$ obeys the same bound as the
$L$-sets for its normalized score, in the indicated direction. A uniform
$L$-subset retains each distinct triple with probability $(L)_3/(n)_3$.

## Graph primes

Write $Q(U)=S(U,U)$ and $r_i(U)=\sum_{j\in U}S_{ij}$. For $i\in U$
let $P_i,N_i$ be its positive and negative neighbors in $U$.
For $n=|U|$,
$$
 D(U)=2(n-2)Q(U)-\sum_{i\in U}(Q(P_i)+Q(N_i)).                       \tag{3}
$$
At fixed $i$, the two equal-sign classes contribute
$|P_i|(|P_i|-1)-|N_i|(|N_i|-1)=(n-2)r_i(U)$.
On opposite classes the third sign is the majority. Their contribution
is $Q(U\setminus\{i\})-Q(P_i)-Q(N_i)$. Summing counts each internal edge
of $U$ exactly $n-2$ times in the deleted sets.

For any nonempty $W$ maximize $|Q(U)|/|U|$ over its nonempty subsets.
Maximality gives $|Q(P_i)|+|Q(N_i)|\le(n-1)|Q(U)|/n$, including empty
classes. Thus $|D(U)|\ge(n-3)|Q(U)|$. If $n\ge L$ this yields
$$
 \frac{|Q(W)|}{|W|}\le\frac{|Q(U)|}{n}
 \le\frac{(n-1)(n-2)}{n-3}\Delta_L
 =\left(n+\frac2{n-3}\right)\Delta_L\le(|W|+2)\Delta_L .
$$
Otherwise $|Q(W)|/|W|\le n-1\le L-1$. Combining these cases, for every
$W$ including the empty set,
$$
 |Q(W)|\le (|W|^2+2|W|)\Delta_L+(L-1)|W|.
$$
Let $X=A\setminus B$, $Y=B\setminus A$, $I=A\cap B$, $T=A\cup B$.
Expansion over the three disjoint parts gives
$$
 2S(A,B)=Q(T)+Q(I)-Q(X)-Q(Y).
$$
For $|A|=|B|=m$, the four sizes sum to $4m-2|I|\le4m$ and their squares
sum to $6m^2-8m|I|+4|I|^2\le6m^2$. This proves the first line of (1).

Conversely $|Q(W)|\le\rho_k |W|^2+(k-1)|W|$ by splitting at $k$.
In (3) use $|Q(U)|\le\rho_k L^2$ for $n=L$ and
$|P_i|^2+|N_i|^2\le(L-1)^2$. Division by $(L)_3$ proves (2).

## Tournament primes

Skew symmetry gives $\sum_{i\in U}r_i(U)=0$. The three products
$S_{ij}S_{ik},S_{ji}S_{jk},S_{ki}S_{kj}$ sum to the score on a distinct
triple. Each of the three ordered sums is the sum of row squares minus
the $n(n-1)$ terms with equal partner labels, so
$$
 D(U)=3\sum_{i\in U}r_i(U)^2-3n(n-1).                                \tag{4}
$$
Thus for $n\ge m\ge L$,
$\sum r_i(U)^2\le n^3(\Delta_L/3+1/m)$.
For $Z\subseteq U$ of size $z$, subtract $z/n$ from its indicator and
apply Cauchy–Schwarz to get
$$
 \left|\sum_{i\in Z}r_i(U)\right|^2
 \le \frac{z(n-z)}{n}\sum_{i\in U}r_i(U)^2.
$$
For $A,B$ both of size $m$, keep $X,Y,I,T$ as above. Exactly
$$
 S(A,B)=\sum_{i\in A}r_i(T)+\sum_{i\in X}r_i(A).
$$
Indeed the first term is $S(A,Y)$ and the second is $S(X,I)$.
With $c=\sqrt{\Delta_L/3+1/m}$, the two terms are bounded respectively
by $|T|\sqrt{m(|T|-m)}c\le2m^2 c$ and
$m\sqrt{|X|(m-|X|)}c\le m^2 c/2$. This proves (1).

Conversely for $|U|=L$, fewer than $k$ rows have $r_i(U)>\rho_k L$,
since otherwise they would contradict the definition of $\rho_k$ against
$U$. The same holds for $r_i(U)<-\rho_k L$. Hence the squared row sum
is at most $\rho_k^2 L^3+2(k-1)L^2$. Drop the negative term in (4)
and divide by $(L)_3$ to get (2).

## A same-size graph estimate from random extensions

Assume $p\ge4L$ and $p\equiv1\pmod4$. The following proof gives
$$
 \rho_L\le 60\Delta_L,
 \qquad
 \rho_L\le
  5\frac{(p-2)_3}{(p-L)_3}\frac{(L)_3}{L^3-6L^2-L}\Delta_L
  \quad(L\ge7).                                                    \tag{5}
$$
In particular the multiplier in the second bound tends to five when
$L\to\infty$ and $L=o(p)$.

The [complete vote identity](paley-distinct-tournament.md) gives
$\sum_k Z_{ijk}=cS_{ij}$, $c=(p-3)/2$, including $i=j$.
Every row of $S$ sums to zero. Let $W$ have size $n\le L$ and extend it
to a uniform $L$-set $W'$ containing it. Then
$$
 \mathbb E D(W')=\alpha_n\bigl[D(W)+b(L-n)Q(W)\bigr],\qquad
 \alpha_n=\frac{(p-L)_3}{(p-n)_3},\quad b=\frac{3c}{p-L-2}.           \tag{6}
$$
Indeed the triple sums with respectively zero, one, two and three
coordinates in the complement, in fixed coordinate positions, are
$D$, $cQ-D$, $D-2cQ$, $3cQ-D$. Sum these with weights
$1,3q_1,3q_2,q_3$ where $q_j=(L-n)_j/(p-n)_j$ and
$(u)_j=u(u-1)\cdots(u-j+1)$. Here
$1-3q_1+3q_2-q_3=\alpha_n$ is the probability of missing three specified
outside points. Also $q_1-2q_2+q_3$ is the probability of including one
specified outside point and missing two others, giving (6).

### A uniform quadratic envelope

Maximize $|Q(W)|/(|W|^2+L^2)$ over all field subsets and call the maximum
$C$. A maximizing set has $n\ge2$, since a pair has nonzero sum.
For $e=\operatorname{sgn}Q(W)$, (3) gives
$$
 eD(W)\ge C\bigl[2(n-2)(n^2+L^2)-n((n-1)^2+2L^2)\bigr]
        =C(n^3-2n^2-n-4L^2).                                        \tag{7}
$$
For $n\ge L\ge7$ the last parenthesis is at least $n^3-6n^2-n$.
The ratio $(n)_3/(n^3-6n^2-n)=1+3(n+1)/(n^2-6n-1)$ decreases for
$n\ge7$. Thus the sampling bound on $D(W)$ gives
$C\le (L)_3\Delta_L/(L^3-6L^2-L)$.

For $n<L$ use (6), (7), $b\ge3/2$ and
$$
 n^3+\tfrac32(L-n)(n^2+L^2)=L^3+\tfrac12(L-n)^3.
$$
Therefore $e\mathbb E D(W')\ge \alpha_2 C (L^3-6L^2-L)$, when
$L\ge7$. In both cases $C\le (L)_3\Delta_L/[\alpha_2(L^3-6L^2-L)]$.
Polarize two $L$-sets as above. Their four auxiliary squared sizes sum
to at most $6L^2$, so $\rho_L\le5C$, proving the second bound in (5).
Since $\alpha_2\ge(3/4)^3$ and the decreasing ratio is five at seven,
the multiplier is at most $25(4/3)^3<60$.

For $4\le L\le6$, apply (6) to a pair. Its $D$ is zero and $|Q|=2$,
hence $1\le L(L-1)\Delta_L/(2\alpha_2 b)$. Since
$\alpha_2 b=3(p-L)(p-L-1)/(2(p-2)(p-4))\ge(3/2)(3/4)^2$, even the
trivial bound $\rho_L\le1$ gives (5).

### Direct two-sample elimination

There is also a formula avoiding maximization. For any $n=|W|\ge3$,
take a uniform $s$-subset of $W$, then extend it to an $L$-set from
the **whole field** as in (6). Write $E_s$ for the expected score and
$A_s=E_s/(\alpha_s(s)_2)$, where $2\le s\le\min(n,L)$.
Sampling the distinct pairs and triples separately gives
$$
 A_s=\frac{s-2}{(n)_3}D(W)+\frac{b(L-s)}{(n)_2}Q(W).
$$
For $2\le r<t\le\min(n,L)$,
$$
 \frac{b(t-r)(L-2)}{(n)_2}Q(W)=(t-2)A_r-(r-2)A_t.                    \tag{8}
$$
Each $|A_s|\le (L)_3\Delta_L/(\alpha_s(s)_2)$.
Formula (8) allows both sample sizes to be chosen for the given $n$.
The case $n=2$ follows directly from (6), and smaller sets have zero sum.

The [finite regression](../../../scripts/probes/probe_paley_one_set.py)
checks both overlap identities, the score formulas, extension and sampling
identities, and the bounds in small fields. These tests supplement the
written deductions.
