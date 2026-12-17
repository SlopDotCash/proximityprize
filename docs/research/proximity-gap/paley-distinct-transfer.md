# Paley bounds after deleting grid sites and collapsing repeated labels

Let $H$ have order $h=2^{30}$ in either of the
[two named fields](new-quotient.md#the-two-named-prime-fields).
Delete any $d\le2^{16}$ sites and write $E$ for the remaining grid.
For $z\in\mathbb F_p^\times\setminus H$, $C\in H$ and
$h/16\le t\le15h/16$ form the [locator labels](paley-locator-exchange.md)
$$
        b+c\prod_{x\in S}(z-x),\qquad
        S\subseteq E,\quad |S|=t,\quad\prod S=C,\qquad c\ne0.
$$
Let $\sigma$ denote the law from a uniform qualifying support
and $U$ the uniform law on the distinct labels.

Make two choices of all the parameters on the same field,
with **different affine centers** $b_1\ne b_2$. Write
$$
 D(\nu_1,\nu_2)=\left\|
  (\sqrt{\nu_1(x)}\chi(x-y)\sqrt{\nu_2(y)})_{x,y}
                    \right\|_{\rm op}.
$$
The following estimates hold at **every** allowed pair of evaluation
points, even when the deleted sets are different.

| Laws | First prime | Second prime |
|---|---:|---:|
| $\sigma_1,\sigma_2$ | $<0.68$ | $<0.68$ |
| Either $\sigma_i$ or $U_i$ on each side | $<1-2^{-40}$ | $<1-2^{-41}$ |

The second row is a strict finite gap. It does not give an asymptotic
power saving. The [almost-everywhere estimate](paley-locator-shifts.md)
is much stronger for the shifts and deletions it covers. The labels
here correspond to the specified support family. Additional bad
scalars from a padded construction need separate treatment.

The proof below uses the analytic inputs of the [grid partition
argument](paley-grid-partition.md). [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDistinctTransfer.lean)
checks six finite inequalities including elimination of the unknown
label counts. The [exact verifier](../../../scripts/probes/probe_paley_distinct_transfer.py)
checks the parameter comparisons and a dependence example.

## Changing the label law

For any two independent probability mixtures, the [mixture
inequality](paley-grid-partition.md#an-explicit-sixth-moment) bounds
the squared norm by the average squared component norm. This follows
by Cauchy–Schwarz since the squared input norms on opposite sides
average independently.

Suppose on the two sides that $\max_x\sigma_i(x)\le 1/u$ and
$D(\sigma_1,\sigma_2)\le a<1$. For $\nu_i=\sigma_i$ put $s_i=u$.
For $\nu_i=U_i$ put $s_i$ equal to the number of distinct labels.
In both cases
$$
     \nu_i\ge (u/s_i)\sigma_i,\qquad
     \max_x\nu_i(x)\le1/s_i .
$$
Here $s_i\ge u$, by summing the atom bound. Split off the indicated
component of each law and bound the norm by one on all other pairs
of components. With $X=D(\nu_1,\nu_2)^2$ and $s=s_1s_2$, this gives
$$
                (1-a^2)u^2\le (1-X)s.
$$
The full Paley matrix has Gram matrix $pI-\mathbf1\mathbf1^*$, so
$Xs\le p$. Multiply the first inequality by $X$ and the second by
$1-X$. Adding eliminates $s$ and gives
$$
                   X\le \frac p{p+(1-a^2)u^2}.                       \tag{1}
$$
We will obtain $a=0.68$, $u=0.99h^2$. Substitution into (1) gives
the second row of the table.

### Why conditioning a representative need not work

Take $p=17$, $H$ the square subgroup, $t=4$, $C=4$, $z=6$,
$b=0$, $c=1$ and no deletions. There are ten supports with eight
distinct labels. Split $H$ into $\{1,4,8,15\}$ and $\{2,9,13,16\}$.
Take two sites of product 15 in each half. The two choices in the
first half are $\{1,15\},\{4,8\}$ and the two in the second are
$\{2,16\},\{9,13\}$. The full labels and the weights given by inverse
multiplicity in the original class are
$$
         \begin{pmatrix}15&7\\7&1\end{pmatrix},\qquad
         \begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}.
$$
If one draws a uniform label then a uniform representative, the
conditional probabilities after this split are proportional to
the second matrix. Its determinant is $3/4$. Thus the two local
supports are dependent. Inequality (1) avoids requiring this
conditional law to factor.

## Nearly constant characters on the retained grid

Use $G=H\times\mathbb F_p^\times$, $N=p-1$, $M=N/h^2$ and
$v_x=(x,z-x)$. For every character $\xi$ of $G$ put
$$
 m_\xi=\mathbb E_{x\in E}\xi(v_x),\qquad
 B=\{\xi:|m_\xi|\ge1-\eta\},\qquad\eta=7.8\cdot10^{-7}.
$$
The mean over $H$ differs from $m_\xi$ by at most $2d/h$.
Thus for every character in $B^{195}$ the full mean has modulus
at least $1-195^2\eta-2d/h>0.97$ by the phase triangle inequality.
The [full-grid cap](paley-grid-partition.md#capping-individual-products)
gives $|B^{195}|\le122M$, with injective projection to the second
character. If $|B|>0.945M$, the [growth bound](paley-grid-partition.md#when-small-products-of-characters-form-a-subgroup)
forces some $B^j$ with $j\le195$ to be a subgroup. Take the least
such $j$ and set $J=B^j$, $D_0=N/|J|$.

By orthogonality on the retained sites one coset of $J^\perp$
contains all but at most $2j^2\eta|E|$ of their vectors $v_x$.
Declare the deleted sites to be erroneous too. The [Wronskian
estimate](paley-grid-partition.md#an-interpolation-bound-with-erroneous-sites)
on the original full grid with $e=2^{16}+2j^2\eta h$ gives
$$
 D_0\ge h(s-e)(h-s-e)/s-h+2s.
$$

| Least power | $s$ | Bound on $D_0/h^2$ |
|---|---:|---:|
| $j\le2$ | $h/128$ | $>0.983$ |
| $j=3$ | $h/128$ | $>0.98$ |
| $4\le j\le195$ | $h/4$ | $>0.52$ |

For $j=3$ the preceding power already contains at least $5|B|/3$
elements, and for $j\ge4$ it contains at least $7|B|/3$. Both
contradict the bounds on $D_0$. For $j\le2$, $D_0$ divides $N$.
The smallest divisors above $0.983h^2$ are respectively
$1\,164\,561\,880\,800\,690\,176$ and
$1\,148\,337\,494\,340\,280\,240$ by the named factorizations.
Both exceed $0.996h^2$. Including the small-$B$ case we have
$$
                         |B|\le M/0.996 .                            \tag{2}
$$

## Keeping the angular integral

Sample a uniform $n$-subset $P$ of $E$, and then a uniform $r$-subset
of $P$. Write $F_{P,r}(\xi)$ for its joint product Fourier coefficient
conditional on $P$. We use the whole retained grid with $r=t$ or
one half of a uniform partition with sizes as equal as possible and
sample sizes $\lfloor t/2\rfloor,\lceil t/2\rceil$ in the respective halves.
Write $V=r(n-r)/n$. For the whole grid $V\eta>48$, and on each
half $V\eta>24$. Indeed in the two cases $k=1,2$ we have
$n\ge(h-2^{16})/k$, $\min(r,n-r)\ge(h/16-2^{16})/k-1$.

In [coefficient extraction](paley-grid-partition.md#subset-fourier-estimates-before-and-after-splitting),
keep the angle dependence when applying the elementary symmetric
mean inequality on $E$. After rotation by the phase of $m_\xi$,
the mean squared factor at angle $v$ is
$1-2(r/n)(1-r/n)(1-|m_\xi|\cos v)$. Thus
$$
 \mathbb E_P |F_{P,r}(\xi)|
 \le 6\sqrt V e^{-V(1-|m_\xi|)}
     \int_{-\pi}^{\pi}e^{-V|m_\xi|(1-\cos v)}\frac{dv}{2\pi}.
$$
Indeed the reciprocal binomial mode probability is at most
$4(4\sqrt V+1)/3\le6\sqrt V$ by Chebyshev. If $|m_\xi|\ge0.97$,
use $1-\cos v\ge2v^2/\pi^2$ and extend the Gaussian integral
to the line. The prefactor including the integral is then at most
$6\sqrt{\pi/(8|m_\xi|)}<12$. Otherwise use $3\sqrt n\le10^5$.

For a tail bound we must count near characters using the **full**
grid. Split at full mean modulus $0.97$. The upper class has at
most $122M$ elements, each with retained modulus at least
$0.97-2d/h>0.96$, so the same prefactor 12 works there. In the
lower class the retained deficit is at least $0.03-2d/h>0.029$,
with $0.029V>400$. Hence
$$
 \mathbb E_P\sum_{\xi\notin B}|F_{P,r}(\xi)|
 \le M(122\cdot12e^{-24}+10^5 h^3 2^{-400})<10^{-7} M .              \tag{3}
$$
The sum over nontrivial pure grid characters has expectation below
$10^{-20}/h$ using their zero full means. For the whole grid these
estimates are deterministic. In particular every prescribed grid
product has probability at least $0.999/h$. Inverting (2) and (3)
gives a maximum conditional atom of at most
$(1/0.996+10^{-7})/(0.999h^2)<1/u$.

## Splitting and the operator norm

Sampling on the two halves gives a uniform support in $E$ by
permutation symmetry before prescribing the product. On each half
require the tail in (3) to be at most $0.01M$ and the nontrivial
pure grid sum at most $0.001$. Using Markov and [conditioning on
the total product](paley-grid-partition.md#conditioning-the-partition)
bounds the conditional failure probability by
$$
 \frac{2\cdot10^{-5}\cdot1.001+2\cdot10^{-17}}{0.999}<0.0001.
$$
Condition on the partition and the product in each half. The two
locator factors are independent. On good partitions their maximum
atoms are at most $(1/0.996+0.01)/(0.999h^2)\le1/m$ with
$m=\lfloor0.98h^2\rfloor$.

Use the [sixth moment estimate](paley-grid-partition.md#an-explicit-sixth-moment)
with this $m$. One refinement is useful. For a nonsquare product
of six linear forms choose a root $w_0$ of odd multiplicity. Its
summand is zero. Substitute $x=w_0+1/v$ in all other terms, clearing
the sixth power denominator. The resulting polynomial has degree at
most five and still has a root of odd multiplicity since the total
degree was even. Its constant coefficient is one. By the
[Weil bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
the original sum has modulus at most $4\sqrt p+1$, including the
cost of excluding $v=0$. Consequently
$$
 \sum_{x,y}|G(x,y)|^6\le(4\sqrt p+1)^2+15p^2/m^3<17p
$$
on both primes. Since $m^2<p$ and $\log m<42$, the squared overlap
sum is still at most $1050m^5$. Thus the good component bound obeys
$$
             D_*^6\le1/m+\sqrt{17\cdot1050\,p/m^3}<0.679^6.
$$
Recombination costs at most $2\cdot0.0001$ in the squared norm.
This gives $D(\sigma_1,\sigma_2)^2<0.679^2+0.0002<0.68^2$
as required.
