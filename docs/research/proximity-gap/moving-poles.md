# Moving poles and sparse ratios in a GRAND list

A list exceeding the GRAND budget at $A\ge k+2^{27}$ on a dyadic
sponsor grid contains **more than $5\cdot10^{17}$ messages** such that
for every ordered triple of distinct members $B,f,g$,
$$
                       \frac{g-B}{f-B}
$$
has over 256 distinct nonzero finite zeros or over 256 distinct nonzero
finite poles, after cancellation. This restriction needs no differential
equation. The proof below bounds the number of possible third messages
for **any two fixed anchors**, even when the three differences share a
large divisor.

On arbitrary grids we also bound populations in rational families,
including every projectively linearizable differential system with
low-degree recovery. For a single system of rank at most 16 with
linear fractional recovery, $A=k+3{,}046{,}931$ already suffices.
Neither the connection nor the rational lifts need a height bound.

These are written results with an
[exact arithmetic verifier](../../../scripts/probes/fourth_order_lists/moving_poles.py).
They leave open the case of large lists avoiding the sparse triples
and outside the controlled families. They give no new unconditional
first-failure threshold.

## Setting

Take distinct sites with one received value each, polynomial messages
of degree at most $D=k-1$, and at least $A$ agreements per message.
Work over an algebraically closed field $F$ containing the coefficients.
Packing an interleaved word into the coefficients of an indeterminate
preserves all hits and distinctness. Use any finite sublist. For the
numerics $n=2^{30}$, $k=n/q$ for $q=2,4,8,16$ and the minimum list
budget is $\lfloor P_{\rm BLS}/2^{128}\rfloor$.

Write
$$
 J(N,a,T)=\left\lfloor\frac{N(a-T)}{a^2-NT}\right\rfloor
                    \qquad (a^2>NT).
$$
This bounds the number $m$ of sets with at least $a$ hits each among
$N$ sites and pair intersections at most $T$. Select exactly $a$
hits per set. The sum of squared site populations is at least
$(ma)^2/N$ and at most $ma+m(m-1)T$.

## A sparse-ratio estimate on the dyadic grid

Normalize a multiplicative coset to $\mu_n$ by scaling. Suppose
distinct nonzero rational functions $R_i$ have at least $a$ hits each
against a common target on $N$ of these sites. Count only hits where
the value is finite and nonzero. Suppose the orders of $R_i$ at zero
lie in an interval of $K$ consecutive integers, and each ratio
$v=R_i/R_j$ has degree at most $H$, at most $d$ distinct nonzero
finite zeros and at most $d$ distinct nonzero finite poles.

Choose positive integers $h,\ell$ with $\ell d<n$ and $hn+\ell H<p$
in sponsor characteristic. Put
$$
 m=(h+1)(\ell+1)-1,\qquad
 W=\left\lfloor\frac{hn+\ell H}{m}\right\rfloor+(m-1)d.
$$
For any power of two $2\le L\le n$, the population is at most
$$
                  \lceil K/L\rceil J(N,a,\max(W,L/2))                 \tag{1}
$$
when the denominator is positive.

Indeed if $v$ is not a scalar times a monomial, the stabilizer of
$v$ under scaling by $\mu_n$ preserves a nonempty set of at most
$d$ nonzero zeros or poles and acts freely there. Thus $v$ has degree
at least $n/d$ over $F(u)$ for $u=X^n$ by the Galois orbit formula.
This proves independence of the rectangle of monomials $u^iv^j$,
$0\le i\le h$, $0\le j\le\ell$.

That independence supplies step 1 of the
[rectangle Wronskian proof](quarter-split-wronskian-suborbits.md#self-contained-wronskian-gcd-bound-in-large-characteristic).
Steps 2–4 apply on the rational line itself, regardless of whether
$u,v$ generate $F(X)$. The span of the $m$ nontrivial monomials
minus one has pole allowance $hn+\ell H<p$ and nonzero ordinary
Wronskian. Each common hit contributes at least $m$ to its order.
The union $S$ of zeros and poles includes zero and infinity and
has size at most $2+2d$. Summing the local inequalities gives
$$
 m\#\{\text{common hits}\}\le hn+\ell H+\binom m2(|S|-2),
$$
giving $W$.

Partition the orders at zero into consecutive intervals of length
$L$. Within one interval a ratio $cX^j$ with $j\ne0$ has
$|j|<L$, so at most $\gcd(n,|j|)\le L/2$ sites can have ratio one.
A constant ratio different from one has none. Applying $J$ in each
interval proves (1).

## A restriction on every large list

Call a triple exceptional if some ordering gives a ratio as in the
opening display with at most $s=256$ zeros and at most $s$ poles
as counted above. Fix distinct anchors $B,f$ of degree at most $D$.
Discard their coincidences and enough further sites to discard $k$
in total. This is possible since there are at most $D$ coincidences.
There remain $N=n-k$ sites and at least $2^{27}$ hits per candidate
third word $g$. Inversion exchanges the two root counts, leaving
three choices of the subtracted word.

* With $B$ subtracted, take $R_g=(g-B)/(f-B)$. Its target is
  $(y-B)/(f-B)$ at a site with mark $y$. Restrict to functions
  satisfying the two bounds $s$. At most $s$ hits are lost to zero.
  The orders at zero lie in $[0,D]-\operatorname{ord}_0(f-B)$
  since $g-B$ is polynomial. Ratios cancel the common denominator. Thus take
  $(K,H,a)=(k,D,2^{27}-s)$ in (1). The same estimate holds with
  $f$ subtracted.
* With $g$ subtracted, take $R_g=(g-f)/(g-B)$, targeting
  $(y-f)/(y-B)$. Drop hits where $y=f$ or $y=B$. These cost at
  most $2s$ since the anchors differ on the retained sites. The
  orders lie in $[-D,D]$ and pair ratios have degree at most $2D$.
  Use $(K,H,a)=(2D+1,2D,2^{27}-2s)$.

Both transformations are injective over $F(X)$ since $f\ne B$.
In both cases the pair ratios satisfy $d=2s$ by taking the union
of one zero set with the other pole set. Here are the resulting
bounds, with the first counted twice.

| Rate | Fixed subtraction | Moving subtraction | Third words per pair |
|---|---:|---:|---:|
| 1/2 | 128 | 384 | 640 |
| 1/4 | 168 | 720 | 1,056 |
| 1/8 | 144 | 392 | 680 |
| 1/16 | 60 | 176 | 296 |

If the last column is $C$, after choosing $j$ words greedily we
exclude at most $j+C\binom j2$ words. This stays below the minimum
budget through $j=5\cdot10^{17}$, proving the claim.

### An application already at $A=k$

For a fixed polynomial $B$ of degree at most $D$, consider all
messages with $g-B$ having at most $d$ distinct nonzero roots.
Count $B$ separately. Taking $R_g=g-B$ costs at most $d$ hits to
zero and its pair ratios meet the same $d$ bounds. In (1) take
$(K,H,N,a)=(k,D,n,k-d)$. Including $B$ gives

| $d$ | Half | Quarter | Eighth | Sixteenth |
|---:|---:|---:|---:|---:|
| 14 | 7 | 29 | 121 | 849 |
| 38 | 7 | 29 | 121 | 35,425 |

For example put $G=g-B$, $C_0=1$ and
$$
 C_{i+1}=mG C_i'+(1-im)G'C_i .
$$
For $2\le r\le15$, $m\ge2$, $m(r-1)\le D$, the entire equation
$C_r=0$ falls in the first row. At a root of multiplicity $t>0$
with initial coefficient $c$, the coefficient at order $r(t-1)$
is $c^r\prod_{j=0}^{r-1}(t-jm)$ by induction. The same calculation
with leading terms at infinity applies to the degree. Since $p>D$,
every nonconstant solution has degree at most $m(r-1)$ and each
root has multiplicity divisible by $m$. Conversely $G=Q^m$ with
$\deg Q<r$ satisfies the equation by
$C_i=m^iG^i Q^{(i)}/Q$ for $Q\ne0$. This covers families of large
coefficient-image degree. The map $[Q]\mapsto[Q^m]$ pulls back a
hyperplane to degree $m$ and is birational onto its image by
triangular recovery of the monic coefficients, so its image has
degree $m^{r-1}$.

More generally, if $\sum_{i=0}^r a_i(X)G^{r-i}m^{r-i}C_i=0$,
with rational coefficients and $a_r\ne0$, the same test works
away from their poles and the zeros of $a_r$. Every lower term
has order at least $rt-i>rt-r$ there. Thus one may use
$d=\lfloor D/m\rfloor$ plus the number of exceptional nonzero
locations.

## Rational families on any grid

Let $\delta=A-D>0$. Suppose each counted message has a representative
$t$ on a projective variety of pure dimension $r$ and degree $e$,
with $f=U(X,t)/V(X,t)$ where the forms are homogeneous of degree
$b\ge1$ in $t$ and $V(X,t)$ is nonzero as a polynomial. Clear
rational coefficients in $X$ once. Their degrees are unrestricted.
Unlike [prefix incidence](pinned-incidence.md), this takes no map
to polynomials on a dense open and allows simultaneous zeros at the
sites.

The population is at most $e(bn/\delta)^r$. When $3\delta\le n$
we can use the smaller bound $eC_r$ where
$$
 C_0=1,\qquad C_i=1+\frac{n-\delta}{\delta}\,bC_{i-1}.            \tag{2}
$$
For projective space and $b=1$ one may round down after each step.

Choose one representative per distinct message. Work inductively
on an irreducible component of dimension $i$ and degree $d$ with
at least one representative. Dimension zero is immediate. At a
site $a$ with mark $y$, expand $E=U-yV$ and $V$ in powers of $X-a$.
Take the first index at which one coefficient is nonzero on the
component. If the coefficient of $E$ is nonzero there, all hits lie
on its proper zero section, since $E=(f-y)V$ at representatives.
Otherwise all misses lie on the proper zero section of the coefficient
of $V$, by the same identity with $f-y$ a unit. Recompute the choice
on each child component.

For $M\ge2$ messages write $z_a$ for the number on the selected side
(hits or misses) at each site. Every two hit sets differ in at least
$2\delta$ places. Hence
$$
        \delta M(M-1)\le\sum_a z_a(M-z_a)
                         \le (M-1)\sum_a z_a .
$$
By Bézout the section components have total degree at most $bd$.
With a per-degree bound $C$ one dimension lower we have $z_a\le
T=bdC$, giving $M\le nT/\delta$ and proving the first bound.

For (2), $M\le2T$ already suffices. Otherwise $z_a(M-z_a)\le
T(M-T)$, giving
$$
 M\le\frac{nT}{\delta}\left(1-\frac{T-1}{M-1}\right)
 \le\frac{nT}{\delta}-(T-1)\le dC_i.
$$
The second inequality uses $M\le nT/\delta$ and $T\ge1$.
For linear sections of projective space every component has degree
one, justifying the intermediate rounding.

## Projective differential systems without a height hypothesis

Over $K=F(X)$ suppose nonzero vectors $z_f$ of length at most
$r+1$ in one common system satisfy
$$
                    z_f'=B(X)z_f+\lambda_f z_f
$$
with a common matrix and arbitrary rational scalars $\lambda_f$.
Assume $f$ is recovered as a quotient of two fixed homogeneous
degree-$b$ forms over $K$ evaluated at $z_f$, with denominator
nonzero. Then the projective-space bound above holds in characteristic
zero or when
$$
                          p>\binom{r+b}bD .
$$

Choose a basis $z_i$ among the vectors. Each nonzero coordinate
$\alpha_i$ in $z_f=\sum_i\alpha_i z_i$ satisfies
$\alpha_i'/\alpha_i=\lambda_f-\lambda_i$. Join indices occurring
together in a support and choose a spanning forest. On its edges
choose nonzero $c_i$ so that $c_i/c_j$ equals one witnessed ratio
$\alpha_i/\alpha_j$ per edge, starting with value one at each root.
Taking logarithmic derivatives along the tree gives
$(c_i/c_j)'/(c_i/c_j)=\lambda_j-\lambda_i$ for any connected pair.
Consequently the coordinates $\alpha_i/c_i$ are projectively
constant under differentiation. In the rescaled basis $c_i z_i$
we obtain parameter points $t_f$ over the constant field $L=F$
in characteristic zero or $L=F(X^p)$ in characteristic $p$.
The latter equality follows by expanding in the basis
$1,X,\ldots,X^{p-1}$ over $F(X^p)$.

In positive characteristic the parameters can still depend on $X$.
To separate them, write $\nu(t)$ for the row of degree-$b$ monomials
in the rescaled coordinates, of length $m\le\binom{r+b}b$.
For an independent variable $Z$ form the matrix over $L[Z]$ with rows
$$
                       [\nu(t_f),-f(Z)\nu(t_f)] .
$$
At $Z=X$ it has a kernel vector given by the transformed recovery
forms, on which every denominator row $[0,\nu(t_f)]$ is nonzero.
Thus each such row individually increases the rank when appended.
Every minor, including in the augmented matrices, has degree at most
$mD$ in $Z$ since only the last $m$ columns depend on $Z$. Evaluation
at $X$ preserves all these ranks since $X$ has degree $p$ over $L$
(or is transcendental in characteristic zero). Over $L(Z)$ each
denominator therefore cuts a proper subspace of the kernel. A finite
union of proper subspaces cannot cover it over this infinite field.
Choose one kernel vector avoiding them all. Its two halves give common
forms representing every $f(Z)$, with parameters now constant relative
to $Z$. Apply (2) over an algebraic closure of $L$ on the original
sites. This uses neither a fundamental matrix nor small degrees for
the vectors.

The first sufficient integer slacks $A-k$ from (2) for one system
are as follows. The verifier checks each preceding integer too.

| Rank | $b=1$ | $b=2$ | $b=3$ | $b=5$ |
|---:|---:|---:|---:|---:|
| 6 | 24 | 49 | 74 | 123 |
| 9 | 18,089 | 36,177 | 54,265 | 90,440 |
| 16 | 3,046,931 | 6,077,077 | 9,089,893 | 15,064,801 |

For a union of systems add their individual charges.

## The Newton example

For the [ordinary Newton equation](trajectory-obstruction.md#an-ordinary-derivative-formulation-checked-in-lean)
let $P$ have degree $k$, $W_0=1$,
$W_{i+1}=P W_i'+(f-iP')W_i$, and $W_{r+1}=0$, $1\le r\le15$.
Putting $z_i=W_i/P^i$ gives $z_i'=z_{i+1}-(f/P)z_i$ and
$f=Pz_1/z_0$, a linear fractional case above.

A sharper bound follows for **all** solutions. Form
$$
                 Q(Z)=\sum_{i=0}^r z_i(X)(Z-X)^i/i! .
$$
Then $\partial_XQ=-(f/P)Q$ by cancellation and $Q(X)=1$.
The coefficients of $P^r Q$ have degree at most $rk$ in $X$
since $\deg W_i\le i(k-1)$. Ratios to any nonzero coefficient
have derivative zero and height at most $rk<p$, so they lie in
$F$ (a nonconstant function in $F(X^p)$ has height at least $p$).
Thus $Q(Z)=Q_f(Z)/Q_f(X)$ with $Q_f\in F[Z]$ of degree at most $r$.
Differentiating in $Z$ at $Z=X$ gives $f=P Q_f'/Q_f$.

Off the zeros of $P$, $Q_f$ cannot vanish, since each root has
multiplicity below $p$ and would give a pole. Distinct messages
therefore have at most $2r-2$ common hits off those zeros, by
the nonzero polynomial $Q_f'Q_g-Q_g'Q_f$ whose top terms cancel
when both degrees are $r$. Discard $k$ sites including all grid
zeros of $P$. At slack $h=A-k$ the population costs
$J(n-k,h,2r-2)$ when defined.

| Rate | First $h$ for $r=15$ | Cap there | Cap at $2^{23}$ | Cap at $2^{24}$ |
|---|---:|---:|---:|---:|
| 1/2 | 122,607 | 723,868,968 | 64 | 32 |
| 1/4 | 150,162 | 2,521,983,025 | 96 | 48 |
| 1/8 | 162,194 | 695,867,806 | 112 | 56 |
| 1/16 | 167,887 | 524,939,970 | 120 | 60 |

Run the verifier from the repository root with

    python3 -B scripts/probes/fourth_order_lists/moving_poles.py

It reports the rectangle and grouping choices, bounds and characteristic
checks using integer and rational arithmetic. The geometric and
differential arguments above are written proofs.
