# Regular solutions with almost all agreements at singular sites

Consider the four profiles of the [order-four reduction](codimension-two-jets.md),
at $n=2^{30}$ on any injective grid over a prime field $p\ge P_{\rm BLS}$.
Use a scalar polynomial after packing the rows at any positive width.
Suppose the list exceeds $\lfloor p/2^{128}\rfloor$ at the indicated
number of errors. The following are necessary conditions, proved below.

| Rate | Errors | Multiplicity $l$ | Minimum jet degree | If linear in $Y_4$ | $\lambda$ |
|---|---:|---:|---:|---:|---:|
| 1/2 | 349,771,139 | 30 | 3 | 3 | 5.8 |
| 1/4 | 598,338,898 | 32 | 3 | 4 | 11.6 |
| 1/8 | 761,205,828 | 39 | 3 | 4 | 23.8 |
| 1/16 | 866,772,171 | 37 | 4 | 5 | 44.8 |

There are at least $10^{34}$ distinct listed polynomials $f$ each
with an irreducible factor $G$ as follows. The factor can depend on $f$.

* $G$ involves $Y_4$, and $G^l$ divides **every** simultaneous
  interpolant in the specified support. The total jet degree of $G$
  meets the minimum in the table.
* $G(X,j_4f)=0$ but $S_f=G_{Y_4}(X,j_4f)$ is a nonzero polynomial.
  Use the primitive representative of $G$ over $F[X]$.
* At **more than 99.99%** of the agreement sites $a$, we have
  $S_f(a)=0$. At these sites, if $G(a,f(a),Y_1,\ldots,Y_4)$ is the
  zero polynomial, the order of $S_f$ there is at least **two**.

In particular, if $A=n-\text{errors}$ and $b_f$ of those singular hits
also have identically zero specialization as above, then
$$
 \max_{X^x Y^e\text{ in }G}\{x+(k-1)|e|\}
       \ \ge\ k-1+\deg S_f\ >\ k-1+0.9999 A+b_f .
$$
This follows from the degree cost of differentiating one jet and
ordinary root counting. The [verifier](../../../scripts/probes/fourth_order_lists/exceptional_hits.py)
uses rational arithmetic throughout.

## What is left after the initial cuts

Write $U=\lfloor W/l\rfloor$, equal to $53,68,83,100$ respectively.
Apply the [codimension-two argument](codimension-two-jets.md) with the
[prefix improvement](pinned-incidence.md), replacing each $P_j$ by
$(n/A)^j$. Write $C$ for the resulting bound off the exceptional
factors. In fact this same $C$ covers every solution except those
**regular** on some exceptional factor. To see this, when a factor
$G$ of the chosen compressed polynomial is exceptional, keep its
singular solutions in the two-equation count. Use $G_{Y_4}$ as the
coprime second equation there. It satisfies inequality (1) in that
argument since its weighted degree is at most that of $G$. The initial
leading-coefficient exclusion and the later choice of a generically
regular derivative are unchanged.

The exceptional factors under consideration thus have derivative
weights $w\ge4$ summing to at most $U$. For a given factor let $d$
denote total jet degree, $t$ the exponent bound in $Y_4$. In particular
$4t\le w\le3d+t$. We give two independent ways of charging the
remaining words.

## Small equations at a transcendental centre

Use units $R=(kn/A)^4$. For $d=1$ the polynomial solutions lie in
an affine linear space of dimension at most four, since the initial
four coefficients at a transcendental centre determine the others by
the linear recurrence. The dimension assertion follows over the
constant field as well, by linear independence under scalar extension.
The ordinary incidence bound on that space costs at most $R$
(each factor is at most $kn/A$). Alternatively the affine Taylor map
with $G=0$ on its initial hyperplane gives the same bound by the
prefix lemma with $c=1$.

For $d\ge2$ choose positive integer $u$ and integer $b\ge0$, with the
small weights in the verifier. Put
$$
 j=ud+bw,\qquad E=j-u-3b,\qquad M=\prod_{i=0}^4(u+ib).
$$
Then $E\ge u$. The regular contribution in units of $R$ is bounded by
$$
        \begin{cases}
          j E^4/M & t=1,\\
          j E^3(E+4(j+b))/M & t\ge2.
        \end{cases}                                               \tag{1}
$$
The second bound follows directly from the extended chart with
$e=E$ and base degree at most $j$. For the first, use only the
initial coordinates. The separant $S$ depends on no $Y_4$. In the
coefficient at offset $h\ge1$ all terms except the unknown linear term
have positive excesses $i+r-4$ summing to at most $h-1$, where $r$
is the offset assigned to a slot $i$. Indeed equality to $h$ would
require every positive offset to be assigned to $Y_4$, which occurs
at most once. Thus $c_{4+h}$ has denominator $S^h$, with numerator of
weight at most $u+4b+hb+h(j-u-4b)$ by induction as in the ordinary
chart. The shorter prefix costs at most $E$ per coefficient. This
proves the first bound. The formula permits arbitrary dependence of
the coefficients on $X$ and a nonconstant coefficient of $Y_4$.

Charge every factor admitting a bound of at most $\lambda w$ in these
units. The cost is at most $R\lambda U$. The verifier tries fifteen
weight choices. This covers all degrees below the minima in the table.
At half rate a cubic linear in $Y_4$ must additionally have derivative
weight in $\{6,7,8\}$ to escape the test. Several higher-degree cases
also fit.

## Looking at the actual agreement site

Fix a site $a$ with symbol $y$. For a given $G$ count the listed
solutions hitting it for which either

1. $S_f(a)\ne0$, or
2. $G(a,y,Y_1,\ldots,Y_4)$ vanishes identically and $S_f$ has
   order exactly one at $a$.

The first case is possible only when the indicated specialization is
nonzero. So the case to be counted is determined by $G,a,y$, before
choosing a solution.

Use $a$ as the Taylor centre, $T=X-a$, $c_0=y$, and four initial
coordinates $c_1,\ldots,c_4$ of weights $1,2,3,4$. If the specialization
is nonzero use the equation as is. Otherwise introduce the slot
$V=(f(a+T)-y)/T$ of weight one and use
$$
             T^{-1}G(a+T,y+TV,Y_1,\ldots,Y_4).
$$
This is polynomial by the specialization hypothesis. Its separant in
$Y_4$ at the initial point is $(S_f/T)(a)$ in local coordinates, hence
nonzero in case 2. At offset $r$, the $V$ slot receives $c_{r+1}$
and the $Y_i$ slot receives $\binom{i+r}i c_{r+i}$ for $i\ge1$.
In the original chart the $Y_0$ slot starts with $y$ and receives
$c_r$ at positive offset.

In either case the coefficient at offset $s$ in the equation before
substituting the slots has weight at most $j+s$ for $j=w+1$.
Indeed a power $V^q$ costs $q$ but contributes at least $q-1$ to
the offset. In particular the initial equation, after setting
$V=c_1$ in case 2, has weight at most $j$ and nonzero last partial
at every point counted. Its zero set there has dimension three.
The extra slot never introduces $c_{4+h}$ at offset $h$. Its offsets
behave like those of $Y_1$ in the weight estimate. Thus the extended
recurrence applies with $b=1$, $w_4=4$, $\delta=j-4$.
Explicitly the coefficient of $c_{4+h}$ is the initial last partial
times $\binom{4+h}4$. Writing $z=c_5$, the numerator over separant
power $h-1$ has weight at most $4+h+(h-1)\delta$ and $z$-degree
at most $h$. The proof is by the same excess sum as in the
[extended chart](extended-taylor-chart.md#one-more-coordinate), since
the weight allowance at offset $s$ uses exactly the $s$ units saved
by having only $h-s$ left for the slots.

There are $24$ lifts per listed initial point after the shifted power
map on the four coordinates. Exclude the centre itself from all
incidence cuts. This leaves $A-1$ required hits on $n-1$ sites, with
$A-1\ge k$. Using (1) of the prefix lemma in the graph embedding of
bidegree $(j-3,1)$, the cost at this site for this factor is at most
$$
         F(w)\left(\frac{k(n-1)}{A-1}\right)^3,\qquad
 F(w)=\frac{j(j-3)^2(j-3+3(j+1))}{24}.
$$
Only regularity at this particular site is used. The derivatives of
coefficients in $X$ may be large in degree, but are constants in
this recurrence.

## Summation

The verifier checks $F(w)/w\le F(U)/U$ for each $4\le w\le U$.
Sum over factors and sites, then charge any word with at least
$A/10000$ counted hits on a factor it solves. This costs at most
$$
      C_{\rm sites}=\frac{10000n}A F(U)
                        \left(\frac{k(n-1)}{A-1}\right)^3 .
$$
In all four cases the verifier confirms
$$
  \lfloor P_{\rm BLS}/2^{128}\rfloor-C-C_{\rm sites}-R\lambda U
                   \ \ge\ 10^{34}.
$$
Every word left has a regular exceptional factor and fewer than
$A/10000$ counted hits on it. The number of actual hits is at least
$A$, which proves the claimed proportion. The simultaneous constraints
on the degree, multiplicity and singular sites leave open whether a
large list of this kind is possible.
