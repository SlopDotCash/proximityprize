# One progression against an arbitrary partner

Let $p$ be an odd prime and $\chi$ its quadratic character, with $\chi(0)=0$. Fix $K,\epsilon,\beta>0$. If $A$ lies in an arithmetic progression of length at most $K|A|$, $B$ is arbitrary,
$$
  |A|,|B|\ge p^\beta,\qquad |A||B|\ge p^{1/2+\epsilon},
$$
then for some $\delta=\delta(K,\epsilon,\beta)>0$,
$$
 \mathcal D(A,B)=\frac{\|(\chi(a-b))_{a\in A,b\in B}\|_{2\to2}}{\sqrt{|A||B|}}
                \ll_{K,\epsilon,\beta} p^{-\delta}.                     \tag{1}
$$
This is a **written** result. It includes arbitrary bounded vertex weights, common projective changes of chart and the balanced scale $p^{1/4+\epsilon}$. A pole costs at most $O(|A|^{-1/2}+|B|^{-1/2})$ by deleting the affected row or column. For background see [Chang, Theorem 8](https://math.ucr.edu/~mcc/paper/131%20DL5.pdf#page=5) and [the earlier mixed slope argument](paley-mixed-slopes.md). We make no priority claim.

## Why keep separate functions for each step?

For widely separated columns the affine copies of $B$ in the [Gram estimate](paley-affine-amplification.md#one-set-with-bounded-doubling) visit many labels. For columns grouped in short intervals, many copies visit the same labels, which weakens that argument. Two nearby columns $b,b'$ instead give their own step $d=b-b'$. After a shift, the two character arguments differ by one in units of $d$. A complete one-variable moment can now replace the two-variable moment. Each $d$ receives only the initial points of the pairs realizing that step. Counting the whole partner set at every step would lose the saving.

Both counts reduce to packing the Fourier supports of dilated functions. The two applications differ in how many endpoints they use for each dilation. We give the argument for a bounded-rank progression first, with an explicit multiplicity cost.

## A Fourier condition on a progression

Let $P=a_0+\sum_{j=1}^R[0,N_j)v_j$ be proper, of fixed rank $R$, $m=|P|$ and $n=|B|$. Put $X=P+P-P$, $D_*=(P-P)\setminus\{0\}$. For a sufficiently small fixed $c_R>0$ put
$$
 S=\{\xi:\|\xi v_j/p\|_{\mathbb R/\mathbb Z}\le c_R/N_j\ \text{for all }j\},
 \qquad
 M=\max\left(1,\max_{u\ne0}\#\{d\in D_*:u/d\in S-S\}\right).
$$
Here residues inside the norm use any integer lift. We will show (1) for $A=P$ whenever
$$
                 m,n\ge p^\beta,\qquad mn\ge M p^{1/2+\epsilon}.       \tag{2}
$$

For $D\subseteq D_*$ let each $F_d$ have Fourier support in $S-S$. Then
$$
 \sum_y\left|\sum_{d\in D} F_d(dy)\right|^2
 \le \frac1p\left|\sum_{d\in D}\sum_x F_d(x)\right|^2
              + M\sum_{d\in D}\sum_x |F_d(x)|^2 .                     \tag{3}
$$
With $\widehat F(u)=\sum_x F(x)e^{-2\pi i ux/p}$, the coefficient of the sum is $\sum_d\widehat F_d(u/d)$. Keep the zero coefficient, use Cauchy on at most $M$ terms for each other frequency, then Parseval. [Lean proves (3)](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDilationPacking.lean) for arbitrary unit dilations, complex functions and a common prescribed Fourier support, including composite moduli.

Partition the torus in coordinate $j$ into $\lceil N_j/c_R\rceil$ equal intervals. Subtracting one residue in the most populated box from all members shows $|S|\gg_R p/m$. Put
$$
 W(z)=\left|\frac1{|S|}\sum_{\xi\in S}e^{2\pi i\xi z/p}\right|^2,
 \qquad \Phi(z)=\frac4m\sum_{a\in P} W(z-a).
$$
For $z\in X$, $a\in P$, every phase before exponentiation in turns is within $2Rc_R$ of an integer. Take $c_R=1/(32R)$. Thus $\Phi\ge1_X$. Also $\Phi\ge0$, its Fourier support lies in $S-S$, and $\sum W=p/|S|\ll_R m$ by orthogonality. If $B_0\subseteq B$ has at most $2h$ points in every translate of $P$, and $w\ge0$ is supported on $B_0$, either choice of sign gives
$$
 F(x)=\sum_b w(b)\Phi(b\pm x),\qquad
 \sum_x F(x)\ll_R m\|w\|_1,\qquad
 \|F\|_\infty\ll_R h\|w\|_\infty.                                    \tag{4}
$$
Indeed the multiplicity of $b-a$ is at most $2h$. The same Fourier support works for both signs. This last smoothing by $P$ avoids any need for a decay estimate on a multidimensional majorant.

## The two uses of the packing bound

Fix $\ell=\min(\epsilon,\beta,1)/(100(R+1))$, $L=\lfloor p^\ell\rfloor$, $k=\lceil1/\ell\rceil$ and $I=[0,L)$. Greedily remove a largest intersection with a translate of $P$ until the partner is exhausted. Collect the removed pieces by dyadic size $[h,2h)$. The union $B_0$ in one class is covered by at most $n/h$ translates of $P$. At the first removal in the class, every translate contained fewer than $2h$ remaining points. Thus (4) applies. Keep the normalization $\sqrt{mn}$ on each class and denote the resulting operator norm by $\Delta$.

### Low occupancy, $h\le p^\epsilon$

Take the [contracted steps](paley-affine-amplification.md#tools-and-conventions) $D\subseteq D_*$ with $|D|\gg_R mL^{-R}$ and $ID\subseteq P-P$. Count single-label visits
$$
 \mu(y)=\sum_{d\in D}\sum_{b\in B_0}1_X(b-dy).
$$
Use (4) with $w=1_{B_0}$, the minus sign and the same function for each $d$. By (3),
$$
          \sum_y\mu(y)^2\ll_R (m|D|n)^2/p+M m|D|nh .
$$
In the family $(B_0-x)/d$ for $x\in X,d\in D$ two copies meeting in $r$ labels contribute $r^2\le nr$ to the ordered-pair count $\Gamma$. Hence $\Gamma\le n\sum_y\mu(y)^2$. The [Gram bound before (5)](paley-affine-amplification.md#one-set-with-bounded-doubling) gives
$$
 \Delta^{4k}\ll_{R,k} \frac{\sqrt{p\Gamma}}{m|D|n^2}
  \ll_R \frac1{\sqrt n}+\frac{\sqrt{p M h L^R}}{mn}.                 \tag{5}
$$
By (2) the second term is $O_R(p^{-\epsilon/2}L^{R/2})$.

### High occupancy, $h>p^\epsilon$

Use the [short cells and the column Gram inequality](paley-mixed-slopes.md#treating-the-large-intersections-together). In each selected translate split the coordinates into intervals of diameter at most $N_j/L^2$. Discard cells of size below $h/L^{2R+1}$. This costs $O_R(L^{-1/2})$ in normalized norm. Write $\Delta'$ for the remaining norm. For each $d\in D_*$ define
$$
  w_d(b)=\sum_{C}\frac{1_C(b)1_C(b-d)}{|C|},
   \qquad \nu(y)=\sum_{d\in D_*}\sum_b w_d(b)1_P(b+dy)
$$
using only retained nonempty cells $C$. They are disjoint. Thus $\sum_d\|w_d\|_1\le n$, $\max_d\|w_d\|_\infty\le L^{2R+1}/h$ and $\sum_y\nu(y)\le mn$. For $d=b-b'$ a shift by $id$ changes $P$ on $O_R(m/L)$ rows and converts the signed pair to $\chi((y+i)(y+i+1))$ with $y=(x-b)/d$. The cited column Gram inequality therefore reads
$$
 (\Delta')^4\ll_R L^{2R}/h+L^{-1}
   +\frac1{mn}\sum_y\nu(y)Z(y),\qquad
 Z(y)=\left|\frac1L\sum_{i\in I}\chi((y+i)(y+i+1))\right|.
$$
Since $P\subseteq X$, (4) with the plus sign majorizes the contribution to $\nu$ at every $d$ by $F_d(dy)$. In particular $\sum_d\|F_d\|_1\ll_R mn$ and $\max_d\|F_d\|_\infty\ll_R L^{2R+1}$. Now (3) gives
$$
             \sum_y\nu(y)^2\ll_R (mn)^2/p+MmnL^{2R+1}.                \tag{6}
$$
The [complete moment](paley-mixed-slopes.md#treating-the-large-intersections-together) gives $\sum_y Z(y)^{4k}\ll_k\sqrt p$. Jensen with weights $\nu/(mn)$ and zero padding, then Cauchy, gives
$$
 \left(\frac1{mn}\sum_y\nu(y) Z(y)\right)^{2k}
   \ll_{R,k} p^{-1/4}+\left(\frac{\sqrt p M L^{2R+1}}{mn}\right)^{1/2}.
$$
Every term saves a fixed power by (2) and the choice of $\ell$. The discarded cells and the $O(\log p)$ classes preserve a power saving. This proves the criterion.

## Rank one

For $P=a_0+[0,m)v$, write $d=jv$ with $0<|j|<m$ and let $r$ be the least absolute integer representative of $v u/d$. The frequency constraint gives $|r|\le 2c_1 p/m$. Hence $jr\equiv u\bmod p$ with $0<|jr|<p/2$. The product is the unique signed lift of $u$ in that interval. Its positive divisors and the two possible signs of $j$ give $M=p^{o(1)}$ uniformly by the elementary divisor bound. For any $\eta>0$ this bound follows from $a+1\le 2^a\le q^{\eta a}$ on sufficiently large primes $q$ and $a+1\ll_{q,\eta}q^{\eta a}$ on the finitely many smaller primes.

Apply (2) with half the original margin and restrict back to $A$, losing a factor at most $\sqrt K$. No upper size cutoff on $m,n$ was used. In particular the rank-one result does not need the sharp finite-field incidence theorem. For higher rank, fixing a single sum of coordinate products does not imply that each summand is fixed. The [number-field criterion](paley-field-packing.md) handles several higher-rank families. A general bound of this strength is still open.

The [probe](../../../scripts/probes/probe_paley_dilation_packing.py) checks (3) on exact Fourier data, the integer lifts, and both visit counts. The Lean result proves the Fourier inequality. The application of the complete moments and the passage to (1) are written mathematics.
