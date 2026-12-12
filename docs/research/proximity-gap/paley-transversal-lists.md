# Lists on a prescribed transversal

The [scalar list criterion](paley-folded-list.md) asks about every choice of markers $W$. One can prescribe a separate interval for each marker and require just a small probability of success. Even the intervals containing the arguments of the quadratic character, one for every unordered pair of markers, can be disjoint. The choices of the small subsets inside the intervals must still be arbitrary.

Fix $0<\tau<1$. For arbitrarily small fixed $\beta>0$ put
$$
 n=\lceil p^\beta\rceil,\qquad
 u=2\lfloor p/(64n)\rfloor,\qquad b=\lfloor u/(16n^3)\rfloor .
$$
Fix **any** $n$ disjoint intervals $I_i$ of length $b$ in $[1,u]$ before choosing the subsets. For example, use
$$
        q_i=2ni^2+i,\qquad I_i=2bq_i+[1,b],\quad 0\le i<n.
$$
These fit because $q_i<2n^3$. The sum $q_i+q_j$ determines $i+j$ modulo $2n$ and hence exactly. It then determines $i^2+j^2$ and the unordered pair. Different unordered pairs therefore give disjoint sum intervals.

The following test is equivalent to unrestricted quadratic Paley discrepancy. For arbitrarily small such $\beta$ there exists $\gamma>0$ such that for all sufficiently large primes and all $n$-element subsets $V_i\subseteq I_i$, independent uniform choices $w_i\in V_i$ with $W=\{w_i:0\le i<n\}$ satisfy
$$
    \Pr\left(\exists x\in W:\ L_W(x)\le
       \tfrac n2(1+p^{-\gamma})\right)\ge \exp(-n^{1-\tau}).             \tag{1}
$$
The list sizes are the scalar ones at $k+1$ hits. The same statement holds with $2L_W(x)-n$ replaced by $\sum_{y\in W}\chi(x+y)$. The forward implication follows deterministically by averaging the rows. We prove the converse.

## Move one rectangle into all the intervals

Given $\epsilon>0$, choose an available $\beta<\epsilon/14$ and then
$$
        0<\delta<\min(\gamma,\beta\tau/2,(\epsilon-14\beta)/4).
$$
Put $\rho=p^{-\delta}$. Suppose there is a rectangle of relative bias at least $\rho$ with both sides of size at least $p^\epsilon$. Reflect the second set to use the sum kernel. By sampling the larger side, take both sizes equal to $M\ge p^\epsilon$, and choose a sign $\sigma$ giving signed sum at least $\rho M^2$.

While a vertex has signed sum below $\rho M/4$ against the current opposite side, delete it. At most $2M$ vertices are deleted, so the sum remaining is at least $\rho M^2/2$. Both remaining sets $X,Y$ have size at least $\rho M/2$, and each row has signed mean at least $\rho/4$ against the opposite set.

Choose $a\ne0,t$ uniformly, and use $aX+t$ for the first $\lfloor n/2\rfloor$ intervals and $aY-t$ for the others. We will select a chart with $\chi(a)=\sigma$. Put $D=p/b\asymp n^4$.

For a fixed vertex and an opposite interval $I$, the sum over the opposite set $P$ is a weighted sample of the original row, with masks $\mathbf1_I(ay\pm t)$. Its expectation before the common sign $\chi(a)$ is the original sum divided by $D$. Its variance is at most $2|P|/D$ by uniformity of the images of two distinct points among ordered distinct pairs. The same bounds apply to occupancies with all weights one.

For an interval on the same side we use
$$
 \mathbb E_{a,t}\left|\sum_{y\in P}\mathbf1_I(ay+t)\chi(a(x+y)+2t)\right|^2
                 \ll |P|\log^2p.                                      \tag{2}
$$
Expand the indicator in normalized additive Fourier coefficients. Their absolute sum is $O(\log p)$, by bounding the coefficient at frequency $0<|l|\le p/2$ by $O(1/|l|)$ using the geometric sum. At frequency zero the two-point character identity gives second moment at most $|P|$. For a nonzero frequency substitute $t=ah$. Up to factors of modulus one the expression at fixed $h$ becomes
$$
              \sum_{y\in P}\chi(x+y+2h)\exp(2\pi i lay/p).
$$
Averaging its square modulus over $a\ne0$ gives at most $p|P|/(p-1)$ by additive orthogonality after including $a=0$. The triangle inequality in $L^2$ proves (2). Reversing the translation gives the same estimate.

## Remove a small number of exceptions

Normalize each sum targeting an interval by its expected occupancy $|P|/D$. Call an error large if the opposite-side sum before multiplication by $\chi(a)$ differs from its expected value, or the same-side sum differs from zero, by more than $\rho/512$ in these units. By the two estimates, the probability for a fixed vertex and target interval is
$$
              O\left(\frac{D^2\log^2 p}{\rho^3 M}\right).
$$
For each interval mark vertices landing there that have a large error to any other interval. Summing the expected marked counts divided by the expected occupancies gives at most
$$
       O\left(\frac{n^2 D^3\log^2p}{\rho^3M}\right)=o(\rho).
$$
Indeed sum first over **all** original vertices of the source side whether or not they land in their assigned interval. Dividing by their side size divided by $D$ gives the additional factor $D$. The last estimate uses $14\beta+4\delta<\epsilon$. By the occupancy variance the probability of any relative occupancy error above $\rho/512$ is $O(nD/(\rho^3 M))=o(1)$. Markov's inequality and the probability $1/2$ of the desired class of $a$ therefore provide a chart meeting all occupancy constraints with marked counts below $\rho/512$ of expected occupancy in every interval.

Delete all marked points, obtaining sets $T_i\subseteq I_i$ of size $\gg \rho M/D\gg n$. For each remaining point, the row average against every opposite interval's remaining set is at least $3\rho/16$, and against every other same-side interval's remaining set at least $-\rho/32$. Indeed, before division by the remaining size, the opposite sum in expected-occupancy units is at least $\rho/4-2\rho/512$ and the internal sum is at least $-2\rho/512$. The remaining sizes in these units lie between $1-2\rho/512$ and $1+\rho/512$.

## Choose one marker per interval

Independently sample one point from each $T_i$. Conditional on one point, the other contributions to its row are independent in $[-1,1]$. Their conditional mean in total, including the fixed diagonal, is at least
$$
      \lfloor n/2\rfloor\,3\rho/16-\lceil n/2\rceil\,\rho/32-1
             \ge n\rho/16
$$
for large $p$. The threshold $np^{-\gamma}$ is $o(n\rho)$. Hoeffding's inequality and a union bound give a success probability in (1) of at most
$$
             n\exp(-c_0 n\rho^2)<\exp(-n^{1-\tau})
$$
for a constant $c_0>0$, by $2\delta<\beta\tau$. First choosing an independent uniform $n$-subset of each $T_i$ and then choosing a point in each gives the same law. Thus some fixed choices $V_i$ violate (1). This proves the equivalence.

The argument is written. It permits a failure of the desired row bound on almost all transversals, provided the stated lower probability holds for *every* choice of subdomains. A proof of that lower probability for the quadratic roots is missing.
