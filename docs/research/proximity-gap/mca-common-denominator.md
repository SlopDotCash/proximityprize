# What one more agreement does to a common denominator

## Why look at both received words before choosing a scalar?

In the [padded transfer](padded-deep-mca.md), a large family of quotient
polynomials survives a divided difference. Each surviving polynomial
gives its own scalar. Yet the pair of received words is remarkably simple.
Multiplying both by the same low-degree polynomial leaves two polynomials.
The spare roots, the quotient map and the special anchor in that construction
all contribute to a single integer, the degree budget for this operation.

Here is why that integer matters. With one more agreement, a polynomial
that vanished on the agreements would have to vanish everywhere. At the
last possible step it is allowed exactly one nonzero shape, the polynomial
with those agreements as its roots. This leaves room for exponentially
many different choices of roots. But products of those polynomials remember
only how often each site was selected. A repeated count can reveal a simple
direction in the original pair of rows.

This gives two results. The first determines the first failing error count
for an explicit restricted class at production length, uniformly in a
degree parameter. The second runs the construction backwards. For example,
on a 256-site domain at dimension 32, a pair of common degree at most three
exceeding the large sponsor budget at 34 agreements must have a direction
of degree one. The domain in this inverse statement need not be smooth.

The degree test is a form of simultaneous rational interpolation. The
lower construction uses the existing padded transfer. The new deductions
here are the exact matching of its cost with a uniform safety bound and
the use of agreement multiplicities to lower the degree of a direction.
I have not established historical priority for either deduction.

## The degree being measured

Write $G\subset F$ for the $n$ sites, $k$ for message dimension, and
$N=n-k$. A **certificate of degree $d$** for received rows $u,v$ consists
of $D\ne0,A,B\in F[X]$ satisfying
$$
  \deg D\le d,\qquad \deg A,\deg B<k+d,\qquad
  Du=A,\quad Dv=B\quad\text{on }G.                                      \tag{1}
$$
The common degree is the smallest such $d$. A single row has the analogous
definition with one numerator. In particular degree zero means a codeword.
We allow $D$ to vanish on the grid. At such sites (1) still requires both
numerators to vanish, while the received values are free.

A bad scalar $t$ has a witness $S\subset G$ and a polynomial $f_t$ of degree
below $k$ agreeing with $u+tv$ on $S$, where $v$ has no representative of
degree below $k$. This is equivalent to failure of a joint explanation on
that witness. The agreement requirement is $|S|\ge n-e$.

## The change at one agreement

For every such witness consider the residual
$$
            R_t=A+tB-Df_t.
$$
It vanishes on $S$ and has degree at most $k+d-1$. The number of distinct
bad scalars admitting a witness with $R_t=0$ is at most
$\max(1,\deg D)$.

Indeed, given two such scalars $a,b$, put $g=(f_a-f_b)/(a-b)$.
Then $Dg=B$ and $f_t-tg$ is the same polynomial $f$ for every such
label, by cancelling $D$. Each witness has some $x$ where $v(x)\ne g(x)$.
Necessarily $D(x)=0$. The equation $f(x)-u(x)=t(v(x)-g(x))$ determines
$t$ uniquely. Thus the labels inject into the roots of $D$.

This proves **safety at $k+d$ agreements for any budget at least $d$**
when $d\ge1$. At $k+d-1$ agreements the remaining labels have exactly
that many agreements and satisfy
$$
             A+tB-Df_t=c_t L_{S_t},\qquad
             L_S(X)=\prod_{x\in S}(X-x),\quad c_t\ne0.               \tag{2}
$$
They include every grid root of $D$ in their agreement set, since (1)
forces $R_t$ to vanish there. We can choose a single witness for each
label. The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/McaCommonDenominator.lean)
checks the zero-residual count, the safety theorem `bound`, the
constant quotient `adjacent` and the compulsory sites `compulsory`.

## Exact first failures under the degree restriction

Take a smooth coset of length $n=2^{30}$ over a field of size $q<2^{256}$
and let $b=\lfloor q/2^{128}\rfloor$. Restrict the maximization in scalar
MCA to pairs of common degree at most $d$. For every integer
$2\le d\le\min(d_0,b)$ the **exact first failing error count** is
$$
                              N-d+1.                               \tag{3}
$$

| Rate | $d_0$ | First failure at $d=d_0$ if $b\ge d_0$ |
|---|---:|---:|
| $1/2$ | 16,777,216 | 520,093,697 |
| $1/4$ | 12,582,912 | 792,723,457 |
| $1/8$ | 12,582,912 | 926,941,185 |
| $1/16$ | 6,291,456 | 1,000,341,505 |

Safety through $N-d$ follows above. To see the other direction, take
$m$ a power of two, $h=n/m$, $j=k/m$, and $Y=X^m$. The image $V$ of
the grid has $h$ elements with $m$ preimages apiece. Use the following
quotient families of polynomials $f$ of degree at most $j$, each with
$j+c$ marked agreements with a single word $w$ on $V$.

* For $c=1$ take $w=Y^{j+1}$. For each $(j+1)$-subset $T$ take
  $f=Y^{j+1}-L_T$.
* For $c=2$ take a largest class of $(j+2)$-subsets with constant term
  $a$ of $L_T$ fixed. Take $w=(Y^{j+2}+a)/Y$ and
  $f=(Y^{j+2}+a-L_T)/Y$. At most $h$ products are possible on a coset.
* For $c=3$ use $h=256,j=128$ only. The
  [reciprocal-tree family](padded-deep-mca.md#the-four-finite-bounds)
  supplies the preceding $c=2$ polynomials with one additional common
  agreement at an anchor $\alpha$ outside every $T$. Change $w(\alpha)$
  to the common value. Scaling the coset scales the locator coefficients
  and preserves the construction.

There are more than $2^{131}$ distinct members in each family used.
For $c=1$ let $h$ run over dyadic lengths from $h_0$ to $n$, where
$h_0=256$ at the first three rates and $512$ at the last rate.
The counts only increase on doubling since one may keep the original
subset in one half and add a fixed $j$ points in the other half.
Use $c=2$ only at $h_0$. The binomial and reciprocal-tree counts at
the starting lengths are checked in the probe below.

The [averaging and collision argument](padded-deep-mca.md#a-transfer-with-an-exact-cost)
gives one omitted power value and one $z\notin V$ with more than $b$
distinct labels $-f(z)$ among the members avoiding the omitted value.
Indeed $(h-j-c)/h>1/4$ leaves more than $2b+1$ members after averaging.
For $2b+1$ retained polynomials the total collision cost is at most
$j b(2b+1)<(q-h)(b+1)$, since $q\ge b2^{128}$, $b\ge2$, and
$h,j\le2^{30}$.

Choose any $0\le g<m$ and let $H$ be the vanisher of $g$ sites in
the omitted fiber. The pair of rows
$$
          u=H w(Y)/(Y-z),\qquad v=H/(Y-z)
$$
has $(j+c)m+g$ agreements at each retained label, witnessed by
$H(f(Y)-f(z))/(Y-z)$ of degree at most $g+(j-1)m<k$. No polynomial
of degree below $k$ represents $v$ there, since multiplying by $Y-z$
would give an identity with $H$ by the root bound, contrary to
$\deg H<m$.

Take $Q(Y)=1,Y,Y(Y-\alpha)$ respectively. Then $Qw$ agrees on the
whole quotient grid with a polynomial of degree at most $j+c$, including
at the exceptional anchor. The choice $D=(Y-z)Q(Y)$ clears both rows.
Its degree is $cm$ and the numerator degrees are at most $k+cm+g$.
Thus (1) holds at
$$
                      d=cm+g+1.
$$
The agreement count is exactly $k+d-1$ as required. At $c=1$ the
intervals $[m+1,2m]$ cover every integer from 2 through $2n/h_0$.
The last $c=2$ and $c=3$ intervals extend the coverage to the table.
This proves (3). It also proves that the constructed pairs have **minimal**
common degree $d$ because any smaller positive degree certificate would
contradict safety. A zero-degree certificate would give a joint explanation
everywhere.

The restriction is substantive. For instance the known
[second-anchor construction](padded-deep-mca.md#a-second-anchor-at-half-rate)
fails already at 520,093,690 errors for $q<2^{256}$ at half rate.
When $b\ge16\,777\,222$, its pair must have common degree at least
16,777,223 by the same argument. Thus even the largest first-row
class in the table excludes relevant witnesses.

## Products that remember only site counts

Here is an inverse theorem at the step in (2). Assume $1\le d\le k$.
Choose one nonzero-residual witness for each of a set of distinct labels.
Suppose two different multisets of $h$ labels have the same sum of
agreement indicators in $\mathbb Z^G$, allowing repetition. Then some
nontrivial linear combination of $u,v$ over the algebraic closure has a
single-row certificate of degree at most
$$
                           d-\lceil d/h\rceil .                    \tag{4}
$$

The issue is that simply cancelling factors of $D$ can lose information
at grid roots. First remove only the sites which are forced by (2).
Let $J$ be the grid roots of $D$, write $Z=L_J$, and let $u_0,v_0$
of degree below $|J|$ interpolate the two rows on $J$, both zero when
$J$ is empty. Use homogeneous binary forms, giving $D$ degree $d$,
$A,B$ degree $k+d-1$, and messages and interpolants degree $k-1$.
This convention includes a possible factor at infinity in $D$. Put
$$
       A'=(A-Du_0)/Z,\qquad B'=(B-Dv_0)/Z .
$$
Both are polynomials by (1). Since $f_t-u_0-tv_0$ vanishes on $J$,
we get the following congruence with the **full original** modulus,
even at repeated roots,
$$
               A'+tB'\equiv c_t L_{S_t\setminus J}\pmod D.        \tag{5}
$$
When $|J|=k$ the message difference is zero and the same formula holds.

The two sums of indicators give equal products of the monic locators
on the right of (5). Write $I,I'$ for the multisets and let
$\gamma=(\prod_{t\in I}c_t)/(\prod_{t\in I'}c_t)$. The binary form
$$
        P(U,V)=\prod_{t\in I}(U+tV)
                  -\gamma\prod_{t\in I'}(U+tV)
$$
is nonzero by unique factorization. But $D\mid P(A',B')$. Split $P$
into $h$ linear factors over the algebraic closure. Distribute the
linear factors of $D$, including all multiplicities, among the $h$
evaluated factors they divide. If any evaluated factor is identically
zero it can take all of $D$. One combination $\alpha A'+\beta B'$ thus
has a common factor $E$ with $D$ of degree at least $\lceil d/h\rceil$.

Now $D/E$ clears the row $\alpha u+\beta v$ to the numerator
$$
   Z\,\frac{\alpha A'+\beta B'}{E}
       +\frac{D}{E}(\alpha u_0+\beta v_0).
$$
Off $J$ this follows by cancellation since $D$ and $E$ are nonzero
there. On $J$ the first term is zero and the interpolants give exactly
the received values. The numerator has homogeneous degree
$k+d-1-\deg E$. This proves (4), also for poles at infinity.

### A concrete inverse statement with descent

Take any 256 distinct sites over a finite field with $q\ge2^{254}$,
$k=32$ and $d=3$. Suppose the pair exceeds the 128-bit budget at
34 agreements. After discarding at most three zero-residual labels,
there are $M>2^{125}$ labels left. If all unordered pair sums were
distinct, including equal summands, they would give $M(M+1)/2$ different
nonnegative integer vectors of length 256 with sum 68. Even allowing
entries above two there are only $\binom{323}{68}<2^{249}$ such vectors.
Hence (4) with $h=2$ supplies a direction of degree at most one.

This direction is unique projectively. Two independent such directions
would give a common degree-two certificate by multiplying the two
denominators and inverting the change of basis. This contradicts safety
at $k+2$ for the chosen scalar witnesses. To apply safety over the
algebraic closure, observe that a linear interpolation system over the
base field is solvable over an extension only if it is solvable over the
base field, by row reduction. Thus all original witnesses remain bad.
The unique projective direction is fixed by Frobenius and so descends
to $F$. Its certificate descends too, by solving the linear system
for its coefficients with a nonzero denominator coefficient fixed to one.

The direction cannot be a codeword. If the two rows are linearly
dependent modulo codewords and some row is nonzero there, every mixture
except possibly one spans the same one-dimensional space modulo
codewords. Explaining such a mixture on any witness explains both rows
there. If both rows are codewords no bad label exists. Consequently
the degree-one direction has one of three familiar forms after subtraction
of a codeword and rescaling.

* A pole off the grid gives $1/(X-a)$ by division of the numerator.
* A pole on the grid leaves one nonzero exceptional coordinate.
* A pole at infinity leaves $X^k$.

This recovers a simple direction without prescribing the location of
the pole or the pattern of agreements. At this length a large witness
of higher common degree could still lack such a direction.

### What breaks at higher degree

At $k+r$ agreements with $r<d-1$, the residual need only be a locator
times a polynomial of degree at most $d-r-1$. A repeated sum still
identifies the product of the locators. The two products of cofactors
need no longer be proportional. The form $P$ above then has coefficients
depending on the site variable. Its factors need not be constant
directions in the pencil of rows. A [second repetition with a shared
label](mca-repeated-sums.md) recovers a polynomial relation or a short
constant direction. The [reflection example](mca-moving-direction.md)
explains why the coefficients may have to move. The
[three-region example](mca-three-regions.md) rules out a universal
small common degree even with witnesses through every site. The
[two-derivative example](mca-derivative-pole.md) operates above the
constant-cofactor boundary at the stronger BLS failure count.

## Verification boundary

The certificate and interpolation implications through (2) are
kernel-checked. The matching construction over the full interval in
(3), the product argument and the inverse statement are written proofs.
The previous [padded transfer](padded-deep-mca.md) has a separate Lean
proof for the unrestricted failure witnesses at the four tabulated
counts. It does not assert the degree restriction.
Run `python3 scripts/probes/probe_mca_common_denominator.py` for the
arithmetic and small-field checks. None of these results determines
the first failure for unrestricted pairs in the sponsor range.
