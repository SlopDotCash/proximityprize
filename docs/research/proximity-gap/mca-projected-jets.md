# Separating projected messages with derivatives at the misses

One might expect a linear combination of all the entries of a
message to forget which sites it hit. That is true if we throw away
the coefficients of the linear combination. If we keep them as
indeterminates, moving a coefficient is a way of asking about one
site. An equation at the projected point can then be differentiated
in a direction which is tangent whenever the message hits that site.

Here is a way to use **all the misses of one message**. Apply the
corresponding differential operators, one per site. They consume
one order of vanishing each at that message. At a second message
they consume nothing at every site it hits. Thus the second
message has some orders left over. This is almost enough to count
the labels by interpolation. Two defects have to be addressed.

* The initial orders need not be equal. Order the messages by
  **initial order plus number of hits**. This converts the leftover
  order into a directed difference between masks.
* Several messages may have nearly the same mask. Such neighbors
  must lie on one affine line in message space. On short lines we
  can separate them by their challenges. On long lines we can
  forget the original challenges, evaluate the lines at one fresh
  challenge, and apply the same argument to a scalar list.

This uses the idea of [separating products](mca-derivative-budget.md)
in the local rings of the projections. It provides an alternative to
successive Bézout intersections with symbolic agreement equations.
The [fourth-moment argument](mca-joint-moments.md) also uses a common
challenge for long lines. Here we first have to transfer an order of
vanishing to that challenge. The combination below is a research
argument. I do not know a prior result giving these estimates.

## What the projection theorem says

Take the BLS prime field, $n=2^{30}=2k$, $A=553650580$,
$J=A-k=16779668$, $e=n-A=520091244$ and
$M=154095187621958656428822154526901524486$. Suppose one received
pair $(u,v)$ admits $M$ distinct genuine labels $t_i$ with polynomial
messages $f_i$ of degree below $k$, each hitting at least $A$ sites
of an injective grid $G$. Take **full** hit sets $S_i$, which is
valid since adding hits preserves genuineness. Put
$$
   C_i=Z_{G\setminus S_i}K[X]_{<|S_i|-k}\subset C=K[X]_{<k},
   \qquad z_{ij}=\sum_{x\in G} V_{jx}f_i(x),\quad 1\le j\le r
$$
over the rational function field $K$ of all the independent $V_{jx}$.
Here $Z_H$ is the monic product over $H$. Write $\nu_B$ for the
degree-$B$ Veronese vector, containing all monomials of that
degree in $r+2$ coordinates. Consider the vector space
$$
      E_B=\sum_i C_i\otimes \nu_B(1,t_i,z_i).
$$
For **every** nonzero $w$ of length $r+2$, over any further field
extension, there exists a nonzero polynomial $P_w$ such that
$$
           X^j P_w\otimes\nu_B(w)\in E_B
                      \qquad (0\le j<s).                       \tag{1}
$$
Here $s$ is as in the table, and $P_w$ has degree at most $k-s$.
The same conclusion holds for every smaller positive $B$ in each
row, by the same inequalities at fixed parameters or by contracting
the excess degree using a linear form nonzero at $w$.

| Projections $r$ | Degree $B$ | Shifts $s$ |
|---:|---:|---:|
| 2 | 1,300,000 | 8,779,669 |
| 3 | 14,000 | 8,779,669 |
| 4 | 700 | 8,779,669 |
| 5 | 80 | 8,779,669 |
| 6 | 16 | 8,779,669 |
| 7 | 4 | 8,779,669 |
| 8 | 1 | 8,779,669 |
| 9 | 1 | 5,779,669 |

For example take $w=(0,0,0,\ldots,0,1)$ with nine projections,
$B=1$. Among sums $\sum_i P_i z_{i9}$, $P_i\in C_i$, imposing
$$
              \sum_iP_i=\sum_i t_iP_i=\sum_i z_{ij}P_i=0
                                    \quad(1\le j\le 8)
$$
still leaves at least **5,779,669** independent results. This is a
lower bound for a hypothetical example. The theorem concerns
generic projections, and the coefficients $P_i$ can change with the
desired output. It does not give pure tensors in the unprojected
joint moments.

## 1. A determinant with many high-order zeros

Fix $1\le m\le J$, $s=J-m+1$ and $D=B(e+m)$. Suppose (1) fails.
Take a basis of the linear functionals killing $E_B$. Apply each
to $X^j P\otimes\nu_B(w)$ with $0\le j<s$ and $P$ of degree
at most $e+m-1=k-s$. The resulting matrix on $e+m$ unknowns has
homogeneous entries of degree $B$ in $w$. Some maximal column
minor is nonzero, since at the exceptional $w$ the map is injective.
Dehomogenizing the first coordinate to 1 gives a nonzero
$Q(T,Z_1,\ldots,Z_r)$ of total degree at most $D$.

At $(t_i,z_i)$ the kernel contains the product of the locator
$Z_{G\setminus S_i}$ with every polynomial of degree below $m$.
The top degree after $s-1$ shifts is at most $k-1$, so these
multiples are admissible. Thus $Q$ vanishes to ordinary total order
at least $m$ at every label, by the [determinant lemma](mca-rational-multiplicity.md).
We will bound the number of such labels for **any** nonzero $Q$.

## 2. Differential separation

Let $L$ be a positive integer. At point $i$ expand a polynomial
in $\tau=T-t_i,\ \xi=Z-z_i$. Give $\tau$ weight $L$ and the $\xi$
variables weight 1. Write $\omega_i$ for the minimum weight with
nonzero coefficient, assigning infinity to zero.

The derivatives act on rational coefficients as well as variables.
For a constant vector $d$ write $\partial_d=\sum_j d_j\partial_{Z_j}$
and
$$
        \mathcal D_x=\sum_j d_j\partial_{V_{jx}}
                         +(u(x)+Tv(x))\partial_d .
$$
The vector $d$ can have independent indeterminate entries kept
constant by all derivatives. In the local coordinates at $i$,
$$
  \mathcal D_x=
  \left.\sum_j d_j\partial_{V_{jx}}\right|_{\tau,\xi}
     +\big(u(x)+t_iv(x)-f_i(x)+\tau v(x)\big)\partial_{d,\xi}.
$$
This follows by differentiating the change of origin. The operator
never increases total degree in $(T,Z)$. It costs at most one unit of
weighted order, and on a hit it costs **zero**. On a miss its part
lowering weight by one is a nonzero scalar times $\partial_{d,\xi}$.

Consider a polynomial $R$ for which some minimum-weight term at $i$
has $\tau$-degree $b$ and $\xi$-degree $c\ge n-|S_i|$. Apply
$\partial_T^b$ first, then $\mathcal D_x$ for every miss of $i$,
and fill out the remaining $c-(n-|S_i|)$ derivatives using
$\partial_d$. Denote the polynomial obtained by $R_i$.
Assume the characteristic exceeds the degrees used. At point $i$
only terms dropping by the full weight $Lb+c$ contribute to the
constant. These give, up to the nonzero factorials and discrepancies,
the homogeneous degree-$c$ part of the $\tau^b$ coefficient evaluated
at $d$. This is nonzero for generic $d$. Terms with smaller
$\tau$-exponent are killed by $\partial_T^b$, and larger exponents
leave a factor of $\tau$. This argument also works when $b=0$.

Order the labels by nondecreasing $\omega_i(R)+|S_i|$, breaking
ties arbitrarily. For each later $j$ the cost at $j$ is at most
$Lb+c-|S_j\setminus S_i|$. Hence
$$
   \omega_j(R_i)\ \ge\ \omega_j(R)-\omega_i(R)+|S_j\setminus S_i|
                         \ \ge\ |S_i\setminus S_j|.             \tag{2}
$$
The same calculation for scalar lists at one common challenge
uses only $Z$, the word $u+tv$ at that challenge and $b=0$.

## 3. Sparse lines and weighted jets

Choose an integer $t_0>1$. Repeatedly remove all remaining labels
on any affine message line $U+tW$ carrying at least $t_0$ of them.
The removed groups are disjoint and the selected lines distinct.
For the residual labels set aside at most $D$ for which $Q(t_i,Z)$
is identically zero. Each such $t_i$ is a root of a fixed nonzero
coefficient of $Q$ in $Z$.

Choose $L$ with $m>\lfloor D/L\rfloor$ and let
$$
        a=\left\lceil\frac e{m-\lfloor D/L\rfloor}\right\rceil,
              \qquad R=Q^a,\qquad h=\lfloor J/2\rfloor .
$$
The weighted order of $Q$ at each remaining label is at most $D$
by restriction to $T=t_i$. Therefore every minimum-weight term
has $\tau$-degree at most $\lfloor D/L\rfloor$ and $\xi$-degree
at least $m-\lfloor D/L\rfloor$. The initial polynomial of a power
is the power of the initial polynomial, so $R$ meets the hypothesis
of Section 2 at every remaining label.

For a fixed $i$, all $j$ with $|S_i\setminus S_j|<h$ lie on
one affine message line with $i$. In fact $i$ and any two such
$j$ share at least $A-2h\ge k$ sites, on which we interpolate $u,v$.
Two distinct labels determine the line. Thus fewer than $t_0$
neighbors need separate treatment. Multiply $R_i$ by the product of
$(T-t_j)^{\lceil h/L\rceil}$ for all such later neighbors. This gives
a polynomial nonzero at $i$ with order at least $h$ at **all** later
labels, and degree at most $aD+t_0\lceil h/L\rceil$.

Multiply this polynomial by each centered monomial of weight below
$h$. These give a basis of the truncated local ring at $i$, since
multiplication by a unit is invertible there. All their jets vanish
at later labels. Thus the combined polynomials are independent by
triangularity. There are at least $\binom{h+r}{r+1}/L$ weighted
monomials per point. Map each ordinary monomial of degree below $h$
to one by replacing the $\tau$-exponent $j$ by $\lfloor j/L\rfloor$.
Each image has at most $L$ preimages. The remaining population is
therefore at most
$$
             L\,\frac{\binom{aD+t_0\lceil h/L\rceil+h+r}{r+1}}
                       {\binom{h+r}{r+1}} .                    \tag{3}
$$

## 4. Rich lines at a common challenge

For a removed line let $c$ be the number of sites of joint
agreement of its two polynomials with $u,v$. Each label on it needs
at least $\max(1,A-c)$ hits elsewhere by genuineness. Each such
site serves at most one label. Consequently each line has at most
$e+1$ labels and $c\ge A-\ell$, where $\ell=\lfloor e/(t_0-1)\rfloor$.
Assume $\ell<J$.

Use a common indeterminate $\theta$, independent of the projection
variables, as challenge. The messages of the lines are now distinct
polynomials over the extended field. They hit the single received
word $u+\theta v$ precisely on their joint sites. On each line
write $z(T)$ for the affine projection of its message. The polynomial
$Q(\theta,Z)$ is nonzero and has order at least
$$
                         m'=m-\lfloor D/t_0\rfloor
$$
at every $z(\theta)$. Indeed the coefficient of $U^\alpha$ in
$Q(T,z(T)+U)$ has $T$-degree at most $D$. At each of the $t_0$
original challenges its order in $T$ is at least $m-|\alpha|$
by the original total order. Thus for $|\alpha|<m'$ it vanishes
identically.

Assume $m'>0$ and put $a'=\lceil(e+\ell)/m'\rceil$,
$h'=J-\ell$. Use Section 2 with $Q(\theta,Z)^{a'}$ and the single
received word, keeping $\theta$ constant under differentiation.
Two distinct messages have at most $k-1$ common hits. Hence
every directed difference of masks has size at least $h'$.
Ordinary jets of order below $h'$ cost $\binom{h'+r-1}r$ per line.
Repeating the triangular count bounds the total removed population by
$$
               (e+1)\frac{\binom{a'D+h'+r-1}r}
                              {\binom{h'+r-1}r}.                \tag{4}
$$

## 5. Combining and interpreting the bounds

Add the floors of (3) and (4) and $D$ for the excluded challenges.
Use $L=\lceil(r+2)D/m\rceil$, $t_0=\lceil128D/m\rceil$. In the
first seven rows use $m=8000000$ and in the last use $m=11000000$.
The [integer check](../../../scripts/probes/probe_mca_projected_jets.py)
verifies that all sums are strictly below $M$. It also checks the
characteristic restrictions for the powers and derivatives. In the
last row the sum is less than $0.801M$. This contradicts the existence
of $Q$ and proves (1).

Several consequences are worth distinguishing.

* Since one can pick a basis of Veronese vectors from the infinite
  field, $\dim E_B\ge s\binom{B+r+1}{r+1}$. Each basis vector has
  its own $s$ independent polynomial shifts.
* Taking $w=(0,0,z)$ in (1) and retaining only the monomials
  involving $Z$ gives pure projected moments in degree $B$, with
  every lower joint moment of total degree at most $B$ cancelled
  (constant powers of the homogenizing variable pad out the degree).
  For lower orders the same $P_w$ works by contraction.
* At degree one projection commutes with the two cancellations
  $\sum_iP_i=\sum_it_iP_i=0$. Apply (1) successively to the first
  $r$ projections with only the last coordinate nonzero, using
  $m=1000,1000,15000,100000,500000,2000000,5000000,11000000$
  at $r=2,\ldots,9$. Adding the [one-projection bound](mca-rational-multiplicity.md)
  gives at least **149,279,689** dimensions in the first joint
  moment space. The sum follows by rank-nullity for the successive
  projections to shorter prefixes.

At higher degrees cancellation after projection can be strictly
weaker than cancellation before projection. In particular the
pure tensors here do not contradict the diagonal contraction in
[joint moments](mca-joint-moments.md). The projected moments allow
different lower-order cancellations for different projection maps.
An upper bound excluding these projected families is still missing.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaProjectedJets.lean)
checks the weighted degree inequality, propagation given the
one-step filtration law, the directed difference bound, the
three-mask intersection estimate and the independent-row count
from triangular jet evaluations. For the last check one first
changes the local basis of rows to obtain the identity on its own
block. For the order calculation one may truncate infinite orders
at any common cap above the initial finite orders. The determinant
construction, differential operators, transfer to rich lines and
the resulting MCA implications are written mathematics.
