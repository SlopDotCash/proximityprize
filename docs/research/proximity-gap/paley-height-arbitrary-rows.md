# Arbitrary Paley rows against Farey fractions

Let $p$ be an odd prime, $\chi$ its quadratic character with $\chi(0)=0$, and $e(t)=\exp(2\pi i t)$. Take an integer $1\le H<\sqrt p$. For each $d\le H$ choose an integer interval $I_d\subseteq[1,d]$, a complex weight $|h_d|\le1$, and a real frequency $\alpha_d$. Put
$$
 S(x,y)=\sum_{d\le H}h_d
      \sum_{\substack{c\in I_d\\(c,d)=1}}
          e(\alpha_d c)\chi\!\left(x-\frac{y+c}{d}\right).
$$
All choices may depend on both $x,y\in\mathbb F_p$. In particular the estimates below apply to the sum over $d$ of the individual maxima in absolute value, since the $h_d$ can align the phases. At $y=0$ the fractions are distinct and the full triangle has $\asymp H^2$ points. Varying the $h_d$ also absorbs the signs between the affine convention and the homogeneous lift $(c,d)$.

For every fixed $\epsilon>0$, the following bounds hold with some $\delta>0$.

* **Every row, independent intervals.** If $H\ge p^{1/6+\epsilon}$ and $\alpha_d=0$ then $|S(x,0)|\ll_\epsilon H^2p^{-\delta}$ for every $x$.
* **Every row, independent linear phases.** If $H\ge p^{1/5+\epsilon}$ the same conclusion holds with arbitrary $\alpha_d$.
* **Arbitrary numerator shift.** For all $x,y$ and all phases the bound holds if
  $$
             H^3\ge p^{1/2+\epsilon},\qquad H^2 r(x)\ge p^{1/2+\epsilon},       \tag{1}
  $$
  where $r(x)$ is the least $\max(|a|,b)$ of a lift $x=a/b$ with $b>0$ and $p\nmid b$.

Thus the first two estimates apply against any prescribed set of finite rows, even one row. Under the first inequality of (1), for arbitrary $y$ and every prescribed row set $X$ with $|X|H^4\ge p^{1+3\epsilon}$ we have
$$
      \sum_{x\in X}\ \sup_{I_d,h_d,\alpha_d}|S(x,y)|
                       \ll_\epsilon |X|H^2 p^{-\delta}
$$
after possibly decreasing $\delta$. Indeed the number of exceptional rows is $O(p^{1+2\epsilon}/H^4)$ by counting integer lifts. At general $y$ the sum counts labels with multiplicity. If $r(y)>H^2$, a coincidence at distinct denominators would express $y$ as $(dc'-d'c)/(d'-d)$, impossible. Thus this last assertion gives genuine sets at all but $O(H^4)$ shifts, a useful guarantee when $H\le p^{1/4-\eta}$.

The main distinction from unrestricted discrepancy is the column structure. A denominator can be selected or omitted and its numerator interval shortened and modulated. A separate arbitrary sign at each numerator is outside these estimates. At the end we give a different operator bound allowing all column weights when the rows have small mean height.

## Proof strategy and analytic inputs

For a low-height row the determinant $ad-bc$ lets us apply the Dirichlet $L$-function estimate in [short twisted intervals](paley-short-twisted-intervals.md#analytic-input-and-verification-scope). The complication in varying $I_d$ is the dependence of a Fourier cutoff on $d$. We control that dependence by counting nearby frequencies. For higher rows the shifts $xd$ become sufficiently spread for a Burgess average. This is related to [Shao's mean-value theorem for separated intervals](https://arxiv.org/abs/1302.0348). We use the classical moment argument directly, counting collisions in a lattice to allow closer shifts, and maximizing over frequencies inside the moment. See also the [Burgess moment in Alsetri and Shao, Lemma 2.4](https://arxiv.org/pdf/2509.07765).

The low-height argument uses the externally verified [Dirichlet zero-free half-plane, theorem 3](https://math.mit.edu/~drew/grh/) via the linked written deduction. The only external estimate in the proof of (1) is the usual Weil bound for complete character sums. These are written estimates. The finite tests below do not check the analytic inputs.

## Low heights with movable endpoints

For zero frequencies and $y=0$ we first prove, for every $\xi>0$,
$$
                  |S(x,0)|\ll_\xi p^\xi H\sqrt{r+H},\qquad r=r(x).              \tag{2}
$$
Fix a minimal lift $(a,b)$, necessarily primitive with $r<p$ (take a centered integer lift for comparison). Absorb the factors $\chi(bd)$ into $h_d$. Möbius inversion puts $c=kc'$, $d=kd'$ at cost $\mu(k)\chi(k)$ in the bracket $\chi(ad-bc)$. For fixed $k$, group by $g=(d',b)$ and write
$$
          B=b/g,\quad d'=gt,\quad N=\lfloor H/(kg)\rfloor,\quad(t,B)=1 .
$$
Omit empty ranges. Then $ad'-bc'=gm$ where $m=at-Bc'$. For each $t$, the allowed $c'$ form an integer interval in $[1,gt]$. Discard $m=0$ and fix the sign $\tau$ of $m$. The positive integer $j=|m|$ is subject to
$$
      j\le 2rN,\qquad j\equiv\tau at\bmod B,\qquad
                     \log(j/t)\in J_t .
$$
Here the third condition encodes the size range of $m$ for that interval of $c'$. More precisely, if the smallest and largest positive values of $\tau m$ in the interval are $l_t,u_t$, take log-endpoints $\log((l_t-1/2)/t)$ and $\log((u_t+1/2)/t)$. Use an empty interval if needed. Each sampled log-ratio is at distance at least $1/(6rN)$ from either endpoint by the mean value theorem. Convolve $\mathbf1_{J_t}$ with a fixed smooth unit-mass bump $\beta_\lambda$ supported on $[-\lambda,\lambda]$, $\lambda=1/(100rN)$, to obtain $W_t$. This preserves all sampled values. The Fourier transform uses kernel $\exp(-iuz)$.

Since $(a,B)=1$, the congruence on units is detected by averaging $\psi(j)\overline{\psi(\tau a t)}$ over all Dirichlet characters modulo $B$, extended by zero off units. For $B=1$ use the constant character. By $B<p$, the Chinese remainder theorem allows the residue mod $p$ to vary independently while fixing the unit residue mod $B$. Therefore $\chi\psi$ is nonprincipal mod $pB$, including for imprimitive $\psi$. Fourier inversion and character orthogonality bound the contribution up to a constant by
$$
  \int_{\mathbb R}\mathbb E_\psi |D_\psi(u)|
                 \left|\sum_{t\le N} z_t\overline{\psi(t)}t^{-iu}
                                     \widehat W_t(u)\right|du,\qquad
  D_\psi(u)=\sum_{j\le2rN}\chi(j)\psi(j)j^{iu},                              \tag{3}
$$
where $|z_t|\le1$ absorbs the remaining weights. For every sufficiently small $\nu>0$ the [localized Mellin estimate](paley-short-twisted-intervals.md#the-two-factors-in-the-mellin-integral) gives
$$
          |D_\psi(u)|\ll_\nu p^{O(\nu)}\sqrt{rN}\,(2+|u|)^\nu .
$$

Set $U_0=r/b\ge1$. Split into $|u|\le U_0$ and $U/2<|u|\le U$ with $U=2^jU_0$, $j\ge1$, using $U=U_0$ for the first piece. On each piece factor $\widehat W_t(u)=m_U(u)\widehat\mu_t(u)$ with
$$
 |m_U(u)|\ll U^{-1}(1+\lambda U)^{-2},\qquad
 \|\mu_t\|_{\rm TV}\ll\log(2p).
$$
For the first piece take $m_U=\widehat\beta_\lambda/U_0$ and $d\mu_t(z)=U_0\mathbf1_{J_t}(z)\,dz$. For the others take $m_U=\widehat\beta_\lambda/(iu)$ and $\mu_t$ the difference of endpoint atoms, zero in the empty case. If $r\le 2b$, all intervals have length $O(\log(2p))$ and $U_0\le2$. If $r>2b$ then $|a|=r$ and all supports of $\mu_t$ lie within $C/U_0$ of $\log r$ for an absolute $C$. In fact $||m|/t-r|\le b$ and the extra padding is at most $1/2$. This also proves the asserted variation bound.

With $\mathcal I$ the current frequency piece, we claim
$$
 \int_{\mathcal I}\mathbb E_\psi
    \left|\sum_{t\le N}z_t\overline{\psi(t)}t^{-iu}\widehat\mu_t(u)\right|^2du
       \ll UN\log^3(2p)\bigl(1+N/(BU_0)\bigr).                              \tag{4}
$$
Expand the square. Only pairs with $t\equiv t'\bmod B$ survive. For $r\le2b$ count all $O(N(1+N/B))$ such pairs and use the variation bound. Otherwise count pairs with $|\log(t/t')|\le4C/U_0$ trivially. They satisfy $|t-t'|\le4CN/U_0$, so there are $O(N(1+N/(BU_0)))$ of them. For each remaining pair, insert the two measures. The frequency $\log(t/t')+z-z'$ has magnitude at least $|\log(t/t')|/2$ on their supports. Integration over at most two intervals thus costs $O(N/|t-t'|)$ before the variation factors. Summing over nonzero multiples of $B$ costs $O(N^2\log(2N)/B)$, admissible since $U\ge U_0$. This proves (4).

Apply Cauchy–Schwarz in $u,\psi$ to the second factor in (3). The piece contributes at most
$$
 C_\nu p^{O(\nu)}\log^2(2p)
        (2+U)^\nu(1+\lambda U)^{-2}
         N\sqrt r\,\sqrt{1+N/(BU_0)} .
$$
Here $N/(BU_0)=Ng/r\le H/r$. Summing the frequency factors costs $O_\nu((rN)^\nu)$ for $0<\nu<1/4$ by splitting at $\lambda^{-1}$. This absorbs the unbounded high frequencies even though the cutoffs depend on the denominator. Finally
$\sum_{k\le H}\sum_{g\mid b}N\le H(1+\log H)(1+\log b)$.
Taking $\nu$ sufficiently small in terms of $\xi$ proves (2).

## Spread of the shifted intervals

For the proof of (1), first remove the coprimality condition and use a triangle of size $L<\sqrt p$. The identity
$$
 \chi\!\left(x-\frac{y+c}{d}\right)=\chi(-d)\chi(c+y-xd)
$$
lets us absorb the first factor into the weight. For $1\le A\le L$ write
$$
 \omega(z)=\#\{(c,d,a):1\le c,d\le L,\ 1\le a\le A,\quad
                              c+y-xd=az\text{ in }\mathbb F_p\}.
$$
The counting box includes all possible intervals. Its mass is $L^2 A$. We have
$$
   \sum_z\omega(z)^2\ll L^2 A\log(2L)
                  \left(1+\frac L{r(x)}+\frac{L^2A}p\right).              \tag{5}
$$

To prove this, write $a=g u$, $a'=g v$ with $(u,v)=1$ and $S/2<\max(u,v)\le S$ on dyadic scales $S=A,A/2,\ldots$ down to $S\ge1$. The collision forces
$$
     (m,n)=(cv-c'u,dv-d'u),\qquad m-xn\equiv (u-v)y\bmod p .
$$
Such pairs lie in $[-LS,LS]^2$ in a translate of the index-$p$ lattice $\Lambda_x$ given by $m-xn\equiv0\bmod p$. Its shortest nonzero sup norm is $r=r(x)$, because any vector shorter than $p$ has a nonzero second coordinate modulo $p$ unless the vector is zero. A box of radius $T$ in any translate contains
$$
                        O(1+T/r+T^2/p)
$$
points. For $2T<r$ there is at most one. Otherwise take a shortest vector $w$, and count lines parallel to $w$ by taking determinants with it. The determinant varies over an interval of length $O(rT)$ in one residue class mod $p$. Along each of $O(1+rT/p)$ lines the points are spaced at least $r$ in sup norm. Multiplying the bounds proves the claim when $2T\ge r$.

For each $(m,n)$ there are $O((L/S)^2)$ lifts to $c,c',d,d'$ because solutions to $cv-c'u=m$ differ by multiples of $(u,v)$ and likewise for $d,d'$. The choices of $u,v,g$ number $O(S^2 A/S)$. The total at scale $S$ is therefore
$$
 \ll L^2 A\left(\frac1S+\frac Lr+\frac{L^2 S}p\right),
$$
which gives (5), including arbitrary translates $y$.

## Burgess averaging with independent phases

For positive integers $J<p$ and $k\ge2$ set
$$
 M(z)=\sup_{\theta\in\mathbb R}
               \left|\sum_{j=1}^J\chi(z+j)e(\theta j)\right|.
$$
For fixed $\theta$ the complete $2k$-th moment is $O_k(pJ^k+\sqrt p\,J^{2k})$. Indeed $O_k(J^k)$ tuples have every label repeated evenly. For all others the product of the linear factors is not a square and the complete sum is $O_k(\sqrt p)$ by Weil. The phases have modulus one. To place the supremum inside the moment, sample $\theta$ on a uniform mesh of $O(J^2)$ points. The derivative has magnitude at most $2\pi J^2$, so some mesh value incurs additive error at most one. Consequently
$$
                  \sum_z M(z)^{2k}\ll_k J^2(pJ^k+\sqrt p\,J^{2k}).           \tag{6}
$$

Let $S_0$ denote the sum at size $L$ without coprimality. Replace $c$ by $c+aj$ in the summand and average over $a\le A$, $j\le J$. Translating each interval changes at most $2aj$ terms, so the cost is $O(LAJ)$. For fixed $c,d,a$, the $j$-sum has absolute value at most $M((c+y-xd)/a)$ by multiplicativity and the phase $\theta=a\alpha_d$. Thus
$$
 \frac{|S_0|}{L^2}\ll\frac{AJ}{L}
       +\frac{\sum_z\omega(z) M(z)}{L^2 A J}.
$$
Hölder bounds the numerator by
$(\sum\omega)^{1-1/k}(\sum\omega^2)^{1/(2k)}(\sum M^{2k})^{1/(2k)}$.
Using (5) and (6) yields
$$
 \frac{|S_0|}{L^2}\ll_k\frac{AJ}{L}
 +\left[
   J^2\log(2L)\left(\sqrt p+\frac p{J^k}\right)
    \left(\frac{1}{L^2 A}+\frac{1}{L A r}+\frac{1}{p}\right)
 \right]^{1/(2k)}.                                                         \tag{7}
$$

Assume (1) and decrease $\epsilon$ to at most $1/10$ if necessary. For $1\le m\le p^{\epsilon/20}$ put $L=\lfloor H/m\rfloor$,
$A=\lfloor Lp^{-\epsilon/10}\rfloor$, $J=\lfloor p^{\epsilon/20}\rfloor$ and choose a fixed integer $k>20/\epsilon$. For sufficiently large $p$ we have $J^k\ge\sqrt p$, $L^2 A\gg p^{1/2+3\epsilon/4}$, $L A r\gg p^{1/2+4\epsilon/5}$ and $AJ/L\le p^{-\epsilon/20}$. Hence (7) saves a fixed power uniformly over the chosen $m$. Möbius inversion of $(c,d)=1$ with $c=mc'$, $d=md'$ changes $y$ to $y/m$, the frequency to $m\alpha_{md'}$, and the interval to $\{c':mc'\in I_{md'}\}$. This is still an allowed interval. The small-$m$ terms sum using $\sum_m L^2\ll H^2$, and the others cost at most $\sum_{m>p^{\epsilon/20}}(H/m)^2\ll H^2p^{-\epsilon/20}$. This proves (1).

## Closing the two all-row ranges

If $H\ge p^{1/6+\epsilon}$ and $r\ge H$, both conditions in (1) hold. For $r<H$, (2) gives $O_\xi(p^\xi H^{3/2})$ when the phases vanish and $y=0$. This proves the first assertion.

For the second let $H\ge p^{1/5+\epsilon}$ and $y=0$. For $r\ge H^{1/2}p^{-\epsilon}$ one has $H^2r\ge p^{1/2+3\epsilon/2}$, so (1) applies. For smaller $r$, invert coprimality as above. At size $L=\lfloor H/m\rfloor$ and fixed $d'\le L$ the inner sum runs over an interval of length at most $L$ with shift $s=c_0-xd'$ where $1\le c_0\le L$. Taking $v=b$ for the primitive lift $x=a/b$ gives $|vs|_p\le 2rL$ and $vL\le rL$. The [linear-phase estimate (1)](paley-short-twisted-intervals.md) bounds this interval sum by $O_\xi(p^\xi r^{1/2}L^{3/4})$, uniformly in the phase. Summing over $d'$ and then $m$ gives
$$
       |S(x,0)|\ll_\xi p^\xi r^{1/2} H^{7/4}
                    \le p^{\xi-\epsilon/2}H^2
$$
with the same implied constant. Choose $\xi<\epsilon/2$.

## A smaller threshold for homogeneous brackets

One further distinction between lifts matters here. For **unweighted homogeneous brackets**
$$
             \sum_{\substack{1\le c\le d\le H\\(c,d)=1}}\chi(xd-c)
$$
one gets $O_\epsilon(H^2p^{-\delta})$ for every finite $x$ already when $H\ge p^{1/8+\epsilon}$. This is the affine sum with the specific weights $h_d=\chi(d)$. At $r<H$, apply (2). At $r\ge H$ use [Alsetri and Shao, Theorem 1.1](https://arxiv.org/pdf/2509.07765), which gives a power saving for proper rank-two generalized arithmetic progressions of size at least $p^{1/4+\epsilon}$. On the whole square $1\le c,d\le H$ the map $xd-c$ is injective, since a collision would give a nonzero vector of sup norm less than $H$ in $\Lambda_x$. Both coefficients are nonzero for large $p$. Use Möbius inversion with $m\le p^{\epsilon/10}$ as before, leaving a negligible tail. At size $L=\lfloor H/m\rfloor$, partition each axis into blocks of length $\lfloor Lp^{-\epsilon/10}\rfloor$ with a possible remainder. The diagonal blocks and remainder strips contain $O(L^2p^{-\epsilon/10})$ labels. Each full block inside the triangle is a proper progression of size $\gg p^{1/4+8\epsilon/5}$, so summing the theorem's bound proves the assertion. Arbitrary $h_d$ would introduce additional weights inside these progressions.

## Sparse rows and unrestricted column weights

For the projective height set $\mathcal R_H$ of the [rational-height operator estimate](paley-rational-height-operator.md), let $X$ be any set of distinct projective rows with primitive lifts $x_i=(a_i,b_i)$ of minimal height $r_i$. Give infinity the lift $(1,0)$. Write $P$ for the quadratic-character bracket matrix on $X\times\mathcal R_H$. For every $\xi>0$,
$$
              \|P\|_{2\to2}^2\ll_\xi H^2+p^\xi H\sum_{i\in X}r_i .          \tag{8}
$$
This allows arbitrary column weights and makes no density assumption on the rows inside their height box. In particular the squared operator norm divided by $|X|H^2$ saves a power when $|X|\ge p^\epsilon$ and the **mean** row height is at most $Hp^{-\epsilon}$. The result persists after a common projectivity, with height measured in the original chart.

Use the same smooth Gram majorant $PP^*\preceq G$ as in the [fourth-trace proof](paley-rational-height-operator.md#a-common-majorant-for-the-varying-smooth-weights). It has $G_{ii}\ll H^2$. For $i\ne j$ use separate determinant limits $Y_i=4r_iH$, $Y_j=4r_jH$. The lattice has index $D=|a_i b_j-b_i a_j|$ coprime to $p$ and a unit multiplier. In each sign quadrant the log cutoffs now end at $\log Y_i,\log Y_j$. The majorant there applies unchanged up to replacing the second derivative cost $p$ by a fixed power of $p$, since every height is at most $p$ and $D\ge1$.

For a fixed multiplier, splitting by the common gcd $g$ with $D$ gives an average over characters modulo $D/g$ of two sums of lengths $Y_i/g,Y_j/g$. Each product is bounded by
$$
             \ll_\nu p^\nu(2+|u|+|v|)^\nu
                                    \frac{\sqrt{Y_iY_j}}{g}
$$
by [the twisted Dirichlet estimate](paley-rational-height-operator.md#why-use-two-determinants), shrinking its auxiliary exponent if necessary. Indeed $p\nmid D$, so multiplying by $\chi$ always produces a nonprincipal character by the Chinese remainder theorem. The moduli and lengths grow at most polynomially in $p$. Summing over $g\mid D$ costs a logarithm. Integration against the common majorant costs at most $p^{O(\nu)}\log^3(2p)$ for $0<\nu<1/2$ by the weighted integral bound there. Choosing $\nu$ sufficiently small proves $|G_{ij}|\ll_\xi p^\xi H\sqrt{r_i r_j}$. Finally
$(\sum_i\sqrt{r_i}|w_i|)^2\le(\sum_i r_i)\|w\|_2^2$
in the off-diagonal quadratic form proves (8).

## Arbitrary denominator sets and multiplicative energy

There is a separate consequence of [Shao, Theorem 1.1](https://arxiv.org/pdf/1302.0348#page=1) that needs no height hypothesis. Let $X,D\subseteq\mathbb F_p^\times$ be arbitrary nonempty sets and $y\in\mathbb F_p$. Put
$$
 m(z)=\#\{(x,d)\in X\times D:xd=z\},\quad M=|X||D|,\quad
 E=\sum_z m(z)^2,\quad R=M^2/E .
$$
For fixed $\epsilon>0$, if $p^\epsilon\le L\le p$ and $LR\ge p^{1/2+\epsilon}$, then for some $\delta>0$ depending only on $\epsilon$,
$$
 \sum_{x\in X,d\in D}\max_{I\subseteq[1,L]\ {\rm interval}}
 \left|\sum_{c\in I}\chi\!\left(x-\frac{y+c}d\right)\right|
       \ll_\epsilon M Lp^{-\delta}.
$$
The numerator labels here are counted without a coprimality restriction. Since $m(z)\le\min(|X|,|D|)$, the hypothesis follows already from $L\max(|X|,|D|)\ge p^{1/2+\epsilon}$. For near-distinct products the criterion is stronger. One example has $|X|,|D|\asymp p^{1/5}$ and $L\asymp p^{3/20}$. The two sets of successive powers of a primitive root with exponent lists $0,\ldots,m-1$ and $0,m,\ldots,(m-1)m$ for $m=\lfloor p^{1/5}\rfloor$ have all $m^2$ products distinct.

To prove it, write $U(z)$ for the maximal interval sum in absolute value starting from $y-z$, dropping the constant sign $\chi(-d)$. It is bounded by twice the maximal prefix sum of length at most $L$. Partition the $p$ starts, represented in $[0,p-1]$, by their residues modulo $L$. Within each class the starts are $L$-separated. For fixed $k$ with $1/(2k)\le\epsilon/4$ the cube-free case of Shao's theorem applies since $L\ge p^{1/(2k)}$. Summing the $L$ class estimates gives
$$
 \sum_z U(z)^{2k}\ll_{\epsilon,k}p^{1/2+1/(2k)+\epsilon/4} L^{2k-1}.
$$
Hölder gives $\sum_z m(z)U(z)\le M^{1-1/k} E^{1/(2k)}(\sum U^{2k})^{1/(2k)}$. After division by $ML$ the bound is $O_{\epsilon,k}(p^{-\epsilon/(4k)})$. This argument also permits arbitrary unit weights on the outside pairs. It still requires actual intervals of numerator labels.

## Finite checks

The [integer verifier](../../../scripts/probes/probe_paley_height_arbitrary_rows.py) checks the Möbius substitutions, movable endpoints and unit conditions, the shifted lattice collision identity, and the Burgess translation with denominator-dependent phases. Run it with

~~~sh
python3 -B scripts/probes/probe_paley_height_arbitrary_rows.py
~~~
