# A half-rate predecessor line from 39 unlabelled supports

Let $n=2^{30}$, $k=n/2$, $e=n/4-1=3l=268435455$ and $l=89478485$.
If a received pair on **any injective grid** gives $M\ge e+2$ bad
scalars at $e$ errors, some **at most 39** of its error sets suffice
to reconstruct its projective syndrome line by linear algebra over
the original field. No scalar labels or syndrome entries are needed.
One may distinguish the roles of the sets by ordering the sample.

This is an existence theorem for a sample. It reduces the exponent in
an exhaustive support search, which is still impractical. It does not
decide existence on the smooth grid. The proof is written, with an
[arithmetic and reconstruction test](../../../scripts/probes/probe_mca_small_sample.py).

## Idea

The [earlier reconstruction](mca-apolar-reconstruction.md) takes $l+3$
arbitrary supports and fits a rational normal curve in coefficient
space. Its other test intersects spans over **all** pairs. I wanted to
know how much data one really needs to determine a single projected
syndrome. Project along one error set. Each other set gives a lift of
the same vector. The difference of two lifts lies in a short
Reed–Solomon code. Thus the ratio of a proposed lift to the correct
one is a rational function on part of the grid. On overlapping parts
it is often the *same* rational function, since comparison needs only
the sum of two small degrees. The important question then concerns
the poles of a single function. Even over the algebraic closure, a
fixed pole survives very few of the tests.

This argument uses more of the locator than a generic dimension
estimate on subspace intersections. The two important ingredients
are the nonvanishing syndrome section at **unmarked** parameters and
the near-constant number of occurrences of each active site. The
previous work cited here uses them in other ways. I have no general
priority claim for rational interpolation or support recovery.

## 1. Projections and differences

Use the [predecessor locator facts](mca-apolar-reconstruction.md#setting-and-inputs)
and the [incidence conclusion](mca-apolar-reconstruction.md#two-facts-about-the-locator).
There are $M=e+2$ or $e+3$ distinct bad parameters $t_i$. Their
syndromes $\lambda_i=\lambda_0^*+t_i\lambda_1^*$ act on polynomials of
degree at most $2e+1$. They are independent in pairs. Each has a unique
lift $u_i$ as a sum of evaluations on its support $D_i$ of size $e$,
all coefficients nonzero. The binary locator $f(T,X)$ of bidegree
$(l,e)$ has no fixed coordinate and the $f_i=f(t_i,X)$ vanish exactly
on $D_i$. Every active site occurs $l-1$ or $l$ times. In particular
their number $N$ is at most $3e+15$. At $M=e+3$ it is $3M$, and at
$M=e+2$ use $N\le\lfloor e(e+2)/(l-1)\rfloor$.

We use one more consequence of the [unit section](rate-half-apolar-predecessor.md).
Whenever $f(t,y)=0$, in affine charts containing the fiber,
$$
                  \lambda_t(f(t,X)/(X-y))\ne0.                 \tag{1}
$$
Indeed the quotient, as a class on the fiber, is nonzero in the
one-dimensional socle at $y$ and zero at all other points. The perfect
pairing multiplied by the unit $W$ cannot annihilate that socle. This
also follows directly by evaluating the divided-polynomial witness at
$y$. Repeated roots are allowed.

Distinguish two indices $j,0$ with maximum overlap $s$ and set
$R=e-s$. For $i\ne j$ put
$$
 B_i=D_i\setminus D_j,\quad b_i=|D_i\cap D_j|,\quad
 G_i=B_0\cap B_i,\quad E_i=B_0\setminus B_i .
$$
Thus $|B_0|=R$. Multiplying the coefficients of $u_i$ by
$f_j(x)/(t_i-t_j)$ gives a lift $w_i$ on $B_i$ of the same functional
$g\mapsto\lambda_1^*(f_jg)$ on degree at most $e+1$. Here
$\lambda_j(f_jg)=0$. These lifts all have full support.

Let the indices with $w_i=w_0$, together with $j$, form a class
of size $d$. They are precisely the original lifts on the projective
line through $u_j,u_0$. Indeed equality of the projected lifts
leaves their normalized difference supported on $D_j$, where the
syndrome map is injective. Conversely collinearity and the original
syndrome labels imply equality off $D_j$ after normalization.
Every site in $U=D_j\cup D_0$ occurs at least $d-1$ times inside
the class, since on a projective line a nonzero coordinate can vanish
at most once. Hence $dR\le e+R$. There is an index outside the class,
as $R\ge1$ and $M>e+1$.

For any outside index $i$, the nonzero difference $w_i-w_0$ has
its first $e+2$ moments zero on $C_i=B_i\cup B_0$. Put
$$
          d_i=|C_i|-e-2=R-b_i-|G_i|-2\ge1 .
$$
Thus $R\ge3$ and $|D_i\cap U|\le R-3$. Write $V_C$ for the monic
vanisher on a set $C$. By Lagrange interpolation
$$
          (w_i-w_0)(x)=H_i(x)/V_{C_i}'(x),\qquad x\in C_i,       \tag{2}
$$
for a nonzero binary form $H_i$ of degree $d_i-1$. Indeed all such
forms give vectors in the kernel by the top coefficient identity,
and their dimension is the full nullity. The affine polynomial
representing $H_i$ may have smaller degree.

## 2. No persistent pole

For any geometric point $y$ of the coordinate line,
$$
                   \#\{i\text{ outside}:H_i(y)=0\}\le l+1 .     \tag{3}
$$
It suffices to prove this at finite $y$ in a convenient chart. Under
a projective coordinate change $X\mapsto(aX+b)/(cX+d)$ the evaluation
weights of a moment functional of degree $e+1$ are multiplied by
$(cx+d)^{e+1}$ up to common scale, using pullback of binary forms.
The derivative of the transformed vanisher in (2) is the old derivative
times a common constant times $(cx+d)^{-(|C_i|-2)}$, by taking products
of differences. Thus $H_i$ transforms as a binary form of degree
$|C_i|-e-3$, including its possible zero at infinity. The same
moment change in degree $2e+1$ followed by contraction with the
transformed $f_j$ gives exactly this change in degree $e+1$.
We may work over the algebraic closure.

If $y\in B_0$, (2) requires $y\in B_i$, giving the bound immediately.
Otherwise a zero excludes $y\in B_i$ and implies equality of
$$
                 A_i(y)=\sum_{x\in B_i}\frac{w_i(x)}{y-x}
                    \quad\text{and}\quad A_0(y)
$$
by partial fractions in (2). If $y\in D_j$, discard the at most $l$
indices with $y\in D_i$. For the remaining indices
$A_i(y)=\lambda_i(f_j(X)/(y-X))/(t_i-t_j)$. This is a nonconstant
fractional linear function by (1) at $j$, so at most one more index works.

Finally take $y\notin D_j\cup D_0$. At every possible zero of $H_i$
the value of $A_i(y)$ equals the specialization at $t_i$ of
$$
 \frac{\lambda_t\left(
       (f_j(X)f(t,y)-f_j(y)f(t,X))/(y-X)\right)}
      {(t-t_j) f(t,y)}.                                         \tag{4}
$$
The divided numerator inside the functional is a polynomial.
Both numerator and denominator have homogeneous parameter degree
$l+1$. The form $f(t,y)$ is nonzero of degree $l>0$ on the projective
parameter line. At any of its roots, different from $t_j$, (1) makes
the numerator nonzero. Thus (4) cannot be constant, and equating it
to $A_0(y)$ gives at most $l+1$ roots. This proves (3).

## 3. A pivot with many comparisons

Our first target is a sample of supports other than $D_j$ for which
the intersection of the evaluation spans on $B_i$ in degree $e+1$
is exactly a line in vector coordinates. If $R=3$, any outside $k$
has $d_k=1$. Then $B_k$ and $B_0$ are disjoint and the space of
differences in (2) is one-dimensional, proving the target with $0,k$.

Suppose $R\ge4$. In this case $d\le5$. In fact incidences on $U$ give
$$
             (e+R)(l-1-d)\le (M-d)(R-3).
$$
For $4\le R\le e/4$ this is impossible even with $d$ replaced by
$1+e/R$ and $M$ by $e+3$. After multiplication by $R$ the difference
of the two sides is concave quadratic and positive at both ends.
For $R>e/4$ use $d\le1+e/R$. Each active site therefore occurs in a
fraction of at least $(l-6)/(e+3)$ of the outside sets. In particular
$s\ge l-10$ by averaging $b_i$.

There is an outside index $k$ with at least $33e/50$ outside indices
$i$ satisfying
$$
             b_i+b_k+|G_i\cap G_k|\ge R-5.                       \tag{5}
$$
We allow $i=k$. Call the indices satisfying (5) good.

* If $s\ge l+e/10000$, maximize $b_k$ outside. The outside mean of
  $b_i$ is at least $l-10$. If fewer than $33e/50$ outside indices
  pass, their proportion is at most $33e/(50(e-3))$. A failed test
  implies $b_i\le R-b_k$, and all indices have $b_i\le b_k$. With
  proportion $33/50$ the upper bound on the mean is
  $(33b_k+17(R-b_k))/50$. This also bounds the mean at any smaller
  proportion, using the uniform bound $b_k$ when $b_k\le R/2$.
  Substituting $b_k\le s$ gives at most
  $(17e-s)/50\le l-e/500000$. Replacing $33/50$
  by $33e/(50(e-3))$ adds less than 4 to this bound. This contradicts
  the lower mean.
* Otherwise maximize $b_k+|G_k|/3$ outside. Its value is at least
  $l+R/9-10$ by the same incidence average. If $m\ge e/3$ outside
  indices failed (5), write $c_x$ for their site counts. Summing over
  the active sites, maximality of $s$ gives
  $$
       \sum_x(c_x-m/3)^2\le me+m^2(s-l+2).
  $$
  Indeed $\sum c_x^2\le me+m(m-1)s$ and $N\le3e+15$.
  Cauchy–Schwarz on $D_j\cup G_k$ bounds the mean of
  $b_i+|G_i\cap G_k|$ from below by
  $(e+|G_k|)/3-\sqrt{2e(5+s-l)}$. Adding $b_k$ gives more than
  $R-5$ since $R\le2l+10$ and $s-l<e/10000$. This contradicts
  failure throughout the subset. There are more than $e-3-e/3$
  good indices, as required.

## 4. Recovering the contracted vector

For $R\ge4$ first choose three auxiliary indices other than $j$
all omitting some $x_0\in D_j$. We can require that the set $Y$
of sites in $D_j$ omitted by at least two of these three has size
at least $2l+1$. To see this, the average $\mu$ of $b_i$ over
the indices other than $j$ is at most $e(l-1)/(M-1)<l$. For
$x\in D_j$ let $I_x$ be the indices omitting $x$. The weighted
mean of the averages of $b_i$ on $I_x$, with weights $|I_x|$, is
$$
          \frac{\sum_i b_i(e-b_i)}{\sum_i(e-b_i)}
                 =\mu-\frac{\operatorname{Var}(b_i)}{e-\mu}<l .
$$
Choose $x_0$ giving an average below $l$. Put $q=|I_{x_0}|\ge2l+2$.
At each $y\in D_j$ the number $a$ of indices in $I_{x_0}$ omitting
$y$ is at least $q-l+1>q/2$. For a uniform triple of distinct
indices from this set the probability of at least two omissions is
$$
           \frac{a}{q}+\frac{a(q-a)(2a-q)}{q(q-1)(q-2)}.
$$
Summing the first term alone gives expected size greater than $2l$.
Choose such a triple before sampling the remaining supports.
Every outside $i$ omits a site of $Y$ because
$b_i\le\min(s,R-3)\le(e-3)/2$.

Keep $0,k$ and sample 33 good indices. They can be chosen so that

1. $H_k$ and the sampled $H_i$ have no common projective zero,
2. the sampled $E_i$ cover $B_0$,
3. each $x\in D_j\setminus Y$ is omitted by at least two distinct
   sampled indices.

Indeed $\deg H_k+|B_0|=2R-b_k-|G_k|-3\le e$. In the large-overlap
case use $b_k\ge l-10$ and $R\le2l-e/10000$. In the other case
use $b_k+|G_k|/3\ge l+R/9-10$ and $R\le2l+10$, giving an upper
bound of $17R/9-l+7<e$. Put $p=(l+1)/(33e/50)$. For uniform
sampling without replacement the probability of any $r$ specified
draws all belonging to a subset of size at most $l+1$ is at most
$p^r$. Apply (3) to the roots of $H_k$, use the occurrence cap on
$B_0$, then allow 33 choices of the possible exceptional draw at
each of the at most $l-1$ sites in $D_j\setminus Y$. The total
failure probability is at most $e p^{33}+33(l-1)p^{32}<1$.

Any proposed common contracted vector has unique lifts $w_i'$ on
the sampled $B_i$, giving forms $H_i'$ by (2). On $E_i$ the entries
of $w_0'/w_0$ equal $H_i'/H_i$, with nonzero denominators. Since
$$
 |E_i\cap E_k|=R-|G_i|-|G_k|+|G_i\cap G_k|\ge d_i+d_k-1
$$
by (5), cross multiplication yields $H_i'H_k=H_k'H_i$
identically. Thus the degree-zero rational function $H_k'/H_k$
has a presentation at every point with nonvanishing denominator
by property 1. It is constant. Property 2 shows $w_0'$ is a scalar
multiple of $w_0$, proving one-dimensionality.

## 5. Recovering the original line

For $R=3$, take two outside indices. Their supports are disjoint
from $U$ because $|D_i\cap U|\le0$. Use the contracted line already
recovered from $0$ and one outside index. Lift a nonzero vector from
it to both outside supports and divide each coefficient by $f_j(x)$.
There are no missing coordinates on $D_j$. The two resulting full
syndromes span the original line. This case needs just four supports.

For $R\ge4$ use the auxiliary triple and the 33-member panel above.
For each panel member $i$ choose $y_i\in Y\setminus D_i$.
The two groups may overlap.

Choose a nonzero vector on the contracted line. For every panel and
auxiliary index lift it on $B_i$ and divide each coefficient by
$f_j(x)$ there. Let $p_i$ be the resulting syndrome in degree $2e+1$.
The $p_i$ have the same contraction. Their differences are therefore
in the evaluation span on $D_j$, since the annihilator of that span
is exactly $f_j$ times polynomials of degree at most $e+1$.
Fix any base index $b$ among them and compute the unique coefficients
$z_i(x)$ of $p_i-p_b$ on $D_j$.

For some vectors $A,V$ on $D_j$ and distinct scalars $a_i$ we have
$$
               z_i(x)=A(x)+a_i V(x) \qquad (x\notin D_i).
$$
Indeed with the original normalization the full syndrome at $i$
after division by $t_i-t_j$ is $\lambda_1^*+\lambda_j/(t_i-t_j)$.
The missing part of its lift is supported on $D_i\cap D_j$.
Thus $A$ lifts $\lambda_1^*-p_b$ and $V$ lifts $\lambda_j$.
A common rescaling changes neither the construction nor the resulting
line. Every $V(x)$ is nonzero.

Change the scalar coordinate so that $a_i=z_i(x_0)$ on the auxiliary
indices. At $y_i$ two auxiliary values now determine an affine
function with nonzero slope. Invert it on $z_i(y_i)$ to recover
the panel parameter. At every $x\in D_j$ there are two auxiliary values if $x\in Y$
and two panel values otherwise. They determine $A(x),V(x)$ in the new coordinate. The vectors $p_b+\operatorname{syn}(A)$ and $\operatorname{syn}(V)$ span the desired line. In all we used at most $3+33+3=39$ supports.

A search can loop over ordered samples and perform these tests. Reject
failed ranks or inconsistent interpolation. On any resulting line
check the actual number of projective hits by intersecting with
support spans and excluding containment, as in the earlier reconstruction.
The existence of a good sample makes this search complete. It supplies
no guarantee that a randomly selected 39 supports would suffice.
