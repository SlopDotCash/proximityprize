# What survives cancellation of every lower moment?

One polynomial message has many coefficients. The same scalar
weights that cancel some of the coefficients can be used to test
their products. Should a family of messages coming from just one
pair of received words have a small number of possible fourth
moments after cancellation of the first three?

At the BLS predecessor the answer must allow at least **1,001
independent fourth moments**, even using only part of the available
locator shifts. There is also an obstruction to explaining the
remaining dependence by formulas of degree three in the choice of
a linear projection. Every such formula misses the same space of
dimension at least **16,729,673**. The conclusions apply to every
hypothetical over-budget example, including the case where the
original compatible pair is unique up to adding codewords and
rescaling.

The trick is to cut a relation by a discrepancy, as in the
[separating product](mca-derivative-budget.md#separation-by-the-missing-sites).
Instead of fixing a label and using all of its misses, at each step
we keep a small nonempty set of labels. This operation stops being
effective when the survivors share enough hits to determine both
received rows. They then lie on an affine line of messages. A line
carrying enough labels can itself be used as a single point, by
evaluating every line at the **same new challenge**. This removes a
large factor from the count, since powers of that challenge no longer
supply independent coordinates.

## 1. Common weights

Use the BLS scalar prime, any injective grid $G$ of size $n=2^{30}$,
$k=n/2$, $d=k-1$, $A=553650580$, $J=A-k=16779668$,
$e=n-A=520091244$ and $M=154095187621958656428822154526901524486$.
Take $M$ distinct genuinely bad labels $t_i$ with messages $f_i$ on
one pair $(u,v)$. Let $S_i$ be the full agreement sets, of size
$a_i\ge A$, and $w_i\in K^k$ the coefficient vectors of the messages.
Work over an infinite extension $K$ of the field. Write
$\nu(X)=(1,X,\ldots,X^d)$, so $f_i(X)=\nu(X)w_i$.

For $1\le s\le J$ use the weights
$$
      P_i\in D_i^s= Z_{G\setminus S_i} K[X]_{<a_i-A+s}.
$$
They have degree below $e+s\le k$. Put
$$
            T_{a,b}(P)=\sum_i P_i t_i^a w_i^{\otimes b}.
$$
At $b=0$ the tensor is the scalar 1. Define
$$
  \mathcal K_b^s=\{T_{0,b}(P): T_{a,c}(P)=0
                              \text{ for } c<b,\ a+c\le b\}.
$$
Write $r_b^s$ for its rank over $K(X)$, meaning the dimension of
the rational span. Its dimension over $K$ is at most $(e+s)r_b^s$.
Indeed there are $r_b^s$ tensor coordinates whose projection
is injective on the rational span, and each coordinate is a polynomial
of degree below $e+s$.

Two facts are essential.

* Contracting any one slot by a constant linear form gives a member
  of $\mathcal K_{b-1}^s$. Multiply the weights by that linear form
  evaluated at $w_i$. The lower cancellations are still present.
* Contracting any one slot by $\nu(X)$ gives **zero**. At each grid
  site the terms that contribute are hits, so the contraction
  replaces one factor by $u(x)+t_i v(x)$. Both sums vanish by the
  lower cancellations. The polynomial degree is at most $2d<n$.

We will prove
$$
                   r_4^{6000000}\ge1001,\qquad
                   r_4^{50000}\ge1.                             \tag{1}
$$

## 2. The cost of a small fourth moment space

Fix $s$ temporarily. The annihilators of the rational spans of
$\mathcal K_b^s$ form a homogeneous ideal in the polynomial algebra
on the dual of $K(X)^k$. Indeed multiplication by a linear form on
the polynomial side is contraction on the symmetric tensor side.
Use the dual of symmetric powers, i.e. permutation-invariant tensors,
so this pairing is perfect also in positive characteristic.
Thus $r_b^s$ is the Hilbert function of a standard graded algebra.

If $r_4^s=0$, all later ranks vanish. If $r_4^s\le1000$, use
[Macaulay's growth theorem, Theorem 2.6](https://msp.org/ant/2015/9-7/ant-v9-n7-p02-s.pdf#page=8).
The degree-four binomial expansion of 1000 is
$\binom{13}4+\binom{12}3+\binom{11}2+\binom{10}1$. Increasing
both indices at every step gives
$$
                  r_b^s\le\sum_{i=0}^3\binom{b+9-i}{9}
                          \qquad(b\ge4).                        \tag{2}
$$
Use the ambient bound $\binom{k-1+b}b$ for $b<4$. Write $R_b$
for these caps, using zero from degree four on in the vanishing case.

## 3. Compressing a relation

Choose an integer $T>2200$ and repeatedly remove all remaining
labels on any affine message line $f(t)=U+tW$ carrying at least $T$
of them, where $U,W$ are polynomials of degree at most $d$.
Let $a$ be the remaining population and $b$ the number of lines
removed. All removed lines are distinct.

On the remaining labels take all the moments $T_{i,j}$ with
$i+j\le L=2770+T$. This joint map is injective. In fact suppose
a nonzero relation holds, and consider just the labels whose weight
polynomials are nonzero. If the support has fewer than $k$ common
hits, at least $k+1$ sites are missed by someone on the support.
Each label misses at most $e$ sites, so a nonempty miss class has
size at most $e/(k+1)$ times the current size. Multiply each weight
by
$$
                    \nu(x)w_i-u(x)-t_i v(x)
$$
at that site. The support becomes exactly this class and the
relation persists with total degree decreased by one, since the
multiplier is affine in $(t_i,w_i)$.

The strict integer comparison $M e^{2770}<(k+1)^{2770}$ forces the
common-hit case before 2,770 consecutive reductions. Interpolating
both rows on $k$ common sites puts the remaining messages on one
affine line. Fewer than $T$ labels remain, and a Vandermonde matrix
in $t_i$ alone separates them. This contradicts nonzero support.

Order the output blocks by increasing tensor degree $j$, then by
challenge degree $i$. Each contributes rank at most $(e+s)R_j$.
On the kernel of earlier blocks, multiply the weights by $t_i$
to the required challenge power, where the index on $t$ now denotes
the label. The resulting lower cancellations are among earlier blocks
since their total degree before reweighting is at most $L$.
The source has dimension at least $sa$. Therefore
$$
               sa\le W_*=(e+s)\sum_{j=0}^L (L+1-j)R_j .         \tag{3}
$$

## 4. Evaluating every large line at one challenge

For a removed line $H$ with polynomials $U_H,W_H$, let $C_H$
be its joint agreement set with $u,v$ and $h_H=|C_H|$. Outside
$C_H$ each site can give at most one label on this line a hit.
Each label needs at least $\max(1,A-h_H)$ such hits by genuineness.
Thus the removed population on that line is at most $e+1$, and
$$
                   h_H\ge A-\ell,\qquad
                   \ell=\left\lfloor e/(T-1)\right\rfloor .
$$
For example, when $h_H<A$ the count is at most
$1+e/(A-h_H)$. In particular $M\le a+(e+1)b$.

Take any sample of at most $N=\lceil2M/(e+1)\rceil$ removed lines.
Choose one generic challenge $z$. The messages $U_H+zW_H$ have
distinct coefficient vectors $w_H(z)$ and agree with $u+zv$ exactly
on $C_H$. Indeed any additional agreement or coincidence of two
messages excludes at most one choice of $z$ per test.
Take the map with blocks
$$
          \sum_H P_H w_H(z)^{\otimes j},\qquad 0\le j\le2200,
          \quad P_H\in Z_{G\setminus C_H}K[X]_{<h_H-A+s}.
$$
It is injective. A singleton support cannot give a relation even
at order zero. Two distinct lines have fewer than $k$ joint hits
in common. Hence the same support reduction works throughout, with
at most $e+\ell$ misses per label, using the affine discrepancy
at $z$. We check $N(e+\ell)^{2200}<k^{2200}$.

On the kernel of all earlier blocks, block $j$ takes values in
the original $\mathcal K_j^s$. Indeed $C_H\subseteq S_i$ for every
removed label $i$ on $H$, so $P_H\in D_i^s$. Interpolate each line
at $z$ from $j+1$ removed labels on it. The same Lagrange coefficients
reproduce every $t^u w_H(t)^{\otimes v}$ with $u+v\le j$.
Multiplying the earlier zero blocks by powers of the common $z$
still gives zero. The disjoint removal sets allow all these choices
to be made at once. In particular there is no multiplicity from the
challenge degree in the bound
$$
                 (s-\ell)\min(b,N)\le V_*=(e+s)\sum_{j=0}^{2200}R_j. \tag{4}
$$

The [verifier](../../../scripts/probes/probe_mca_joint_moments.py)
checks these comparisons using integers. In both rows one has
$V_*<(s-\ell)N$ and
$$
             (s-\ell)W_*+s(e+1)V_*<s(s-\ell)M.
$$

| $s$ | $T$ | $\ell$ | Assumed fourth rank at most |
|---:|---:|---:|---:|
| 6000000 | 3000 | 173421 | 1000 |
| 50000 | 1000000 | 520 | 0 |

Equations (3) and (4) now contradict $M\le a+(e+1)b$ in each case.
This proves (1).

## 5. The same subspace escapes all cubic tests

Let $C=K[X]_{<k}$. For a linear projection $V$ of the coefficient
vectors define
$$
     W(V)=\left\{\sum_i P_i(Vw_i): P_i\in D_i^J,\
                  \sum_iP_i=\sum_it_iP_i=0\right\}\subseteq C.
$$
Test this space by a polynomial map $D:V\mapsto C^*$ of degree at
most three such that $D(V)$ kills $W(V)$ for every $V$. There is one
subspace of $C$ of dimension at least **16,729,673** killed by all
these $D(V)$ simultaneously, for all projections.

Take any $T\in\mathcal K_4^J$. Denote contraction of its four slots
with $U$ by $T(U)$. Then
$$
                 D(V)T(U+tV)=D(V)T(U).
$$
Every term involving $V$ in the expansion is killed, because we
can contract the other three slots first, getting a member of
$\mathcal K_1^J$, and the last contraction by $V$ gives a member
of $W(V)$. Now substitute $V=U+tW$ and use translation by $-V$.
This gives
$$
        D(U+tW)T(U)=(-t)^4 D(U+tW)T(W).
$$
The left side has degree at most three in $t$. It vanishes
identically by divisibility. Taking $t=1$ and arbitrary $W$ shows
$D(V)T(U)=0$ for all $U,V$. The characteristic exceeds four, so
polarization shows that **all coefficient polynomials** of $T$
are killed.

By (1) choose a nonzero $T\in\mathcal K_4^{50000}$. Its coordinate
polynomials span at least five dimensions. To see this, contract
the four slots with $\nu(Y_1),\ldots,\nu(Y_4)$ at independent
indeterminates. This gives a nonzero polynomial in their span
after extension of scalars, since the coefficients of the monomials
in the $Y_i$ recover every coordinate. But it vanishes at $X=Y_i$
for every $i$ by the diagonal identity in Section 1. Evaluation at
four generic points is injective on any fixed polynomial space of
dimension at most four. Indeed one can successively choose points
where some element of the remaining kernel is nonzero.

Finally $T,XT,\ldots,X^{J-50000}T$ all belong to $\mathcal K_4^J$
by shifting the weights. Each step of adjoining the next shift of a
nonzero polynomial space adds at least one dimension by the highest
degree. Thus the common annihilated space has dimension at least
$5+J-50000$ as claimed.

This conclusion concerns the **polynomial dependence on the
projection**. It does not imply that $W(V)$ itself contains the
indicated subspace for every $V$. The annihilator of $W(V)$ might
require generators of degree greater than three in $V$. Likewise,
(1) is a necessary lower bound on fourth moments. No universal
upper bound contradicting it is known here.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaJointMoments.lean)
checks the sparse-class estimate, the iteration from the support
reduction, combining the two population inequalities and the
single-variable divisibility step. The contractions, line
interpolation, growth theorem application and interpretation for the
original messages are written mathematics.
