# A pair can have maximal common degree and an over-budget family through every site

The [restricted thresholds](mca-common-denominator.md) suggest an inverse
question. If many challenges work, must the two received rows come from
a simple rational function pair? One immediate problem is that we could
change the received values on sites never used in the agreement sets.
A stronger conjecture would require abundant witnesses through every site.

**This stronger conjecture is false at all four production rates.**
The construction here uses three local polynomial explanations. They
agree on $k-1$ sites. One more shared site would force them to coincide
identically. Inside each region the polynomial explanation is invisible
to the bad-label test. Globally the three explanations prevent any
simplification of the denominator.

## Statement

Let $n=2^{30}$, $N=n-k$, and let $G$ be any multiplicative coset of
order $n$ in a finite field of size $2^{254}\le q<2^{256}$.
For the following error counts there exists one received pair such
that **each site** lies in witnessing agreement sets for more than
$2^{128}$ distinct bad scalars. Its common degree is the largest
possible on any grid of the given size. There is also no nontrivial
polynomial relation $au+bv=c$ on $G$ with
$\deg a,\deg b<L$ and $\deg c<k+L-1$.

| Rate | Errors | Common degree $d_*$ | $L$ |
|---|---:|---:|---:|
| $1/2$ | 532,676,608 | 357,913,942 | 178,956,971 |
| $1/4$ | 801,112,064 | 536,870,912 | 268,435,456 |
| $1/8$ | 935,329,792 | 626,349,398 | 313,174,699 |
| $1/16$ | 1,004,535,808 | 671,088,640 | 335,544,320 |

These error counts are above earlier unrestricted failure witnesses.
The point of the result is to refute a proposed inference about
structure, independent of whether the threshold is attained here.

## Three incompatible explanations

Choose $O$ of size $k-1$. Split the remaining $N+1$ sites as evenly
as possible into three sets $T_0,T_1,T_2$. Let
$$
 J=L_O,\quad u_*=J1_{T_1},\quad v_*=J1_{T_2},\quad
 L=\lfloor(N+1)/3\rfloor,\quad d_*=\lfloor 2(N+1)/3\rfloor.
$$
On each $O\cup T_i$ this is a pair of degree-below-$k$ polynomials.

Suppose a nonzero $D$ of degree at most $d<d_*$ clears $u_*,v_*$ to
$A,B$ of degrees below $k+d$. Both numerators vanish on $O$, so
$A=JA'$ and $B=JB'$ with $\deg A',\deg B'\le d$. Now

* $A'$ vanishes on $T_0\cup T_2$.
* $B'$ vanishes on $T_0\cup T_1$.
* $D-A'-B'$ vanishes on $T_1\cup T_2$.

Every one of these unions has size at least $d_*$. Hence all three
polynomials vanish identically, a contradiction. Conversely at degree
$d_*$ any two rows have a certificate. The number of coefficients
$d_*+1+2(k+d_*)$ exceeds $2n$. A nonzero solution has $D\ne0$ since
a pair of numerators of degree below $k+d_*\le n$ vanishing everywhere
is zero.

For the second assertion, a relation $au_*+bv_*=c$ of the indicated
degrees would have $c=Jc'$ with $\deg c'<L$. The polynomials $c'$,
$a-c'$ and $b-c'$ vanish on $T_0,T_1,T_2$ respectively, each of size
at least $L$. This leaves only the trivial relation.

## Why the witnesses and the obstruction coexist

For **any** other rows $U,V$ consider
$$
                  (u,v)=(u_*,v_*)+\epsilon(U,V).
$$
At $\epsilon=0$ both linear systems just proved injective, at common
degree $d_*-1$ and relation bound $L$, have a nonzero full-column
minor. Each determinant is a polynomial in $\epsilon$ of degree at
most its number of rows, respectively $2n$ and $n$. Thus some nonzero
$\epsilon$ preserves both, since $q-1>3n$.

Every witness for $U,V$ contained in a single $O\cup T_i$ survives
for this choice. Multiply the folded message by $\epsilon$ and add
the folded local polynomial. A joint explanation could be subtracted
and divided by $\epsilon$ to give one for $U,V$ on the original
witness. The only remaining problem is to put many witnesses inside
each region while covering every site.

## A simultaneous choice of the quotient families

Use $h=512$ for the first three rates and $h=1024$ for sixteenth
rate. Put $m=n/h,\ j=k/m,\ b=\log_2 h$. Use the $h$ fibers of $Y=X^m$,
each of size $m$, and index the power values by $\mathbb Z/h$ on
their multiplicative coset. We will use the same fixed product of
$j+2$ power values throughout. Equivalently prescribe their index
sum to be zero modulo $h$.

Select two disjoint collections of $b$ disjoint pairs of indices.
Within each collection prescribe the differences
$1,2,4,\ldots,2^{b-1}$. To see existence, when choosing the initial
index of a pair each previously used index forbids at most two choices,
and $8b<h$. Include all these $4b$ fibers among the $j-1$ full fibers
of $O$. This is possible since $j\ge64$. Fill out $O$ with $m-1$
sites $Z$ of one further fiber. Write $H=L_Z$.

Order the remaining sites by fibers, beginning with the one leftover
site of the padding fiber. Cut this order into the three balanced
blocks. Each block contains at least $\lfloor(h-j)/3\rfloor-1$ whole
fibers, since an interval of length $s$ in the fiber order contains
at least $\lfloor s/m\rfloor-1$ of them. Consequently every local
region contains at least
$$
                   t_0=j-1+\lfloor(h-j)/3\rfloor-1
$$
whole fibers other than the padding fiber.

Fix a target site $x$. Choose a region containing it. If $x\notin Z$,
take its power value as a mandatory index, retaining at least the site
$x$ itself from that fiber. For $x\in Z$ take any mandatory full fiber
other than the padding fiber. Choose one collection of correcting pairs
avoiding the mandatory index. From the full fibers of the region outside
that collection and the mandatory index choose $j+1-b$ arbitrary ones.
Fill the remaining $b$ positions by one member of each correcting pair.
The two choices at the successive pairs change the sum by the binary
place values, so exactly one choice gives the prescribed sum. In this
way each target has at least
$$
                         \binom{t_0-2b-1}{j+1-b}>2^{129}
$$
different masks. The free choice is recoverable by deleting the fixed
mandatory index and correcting pairs. Each mask supplies $j+1$ full
fibers away from $Z$, one mandatory site away from $Z$, and all of
$Z$, for a total of at least $(j+2)m=k+2m$ sites. These sites include
the target, also when the mandatory site is the one remaining point
of the padding fiber.

## One pair for all targets

For each mask $T$ let $L_T$ be its monic locator in the power variable.
Its constant term $c$ is independent of $T$. Set
$$
 w(Y)=(Y^{j+2}+c)/Y,\qquad f_T=(Y^{j+2}+c-L_T)/Y.
$$
The $f_T$ are distinct of degree at most $j$ and agree with $w$ on
their masks. For each target retain $2^{129}$ of these polynomials.
For a uniformly chosen $z$ outside the power image, the expected sum
over all targets of the numbers of equal-evaluation pairs within each
target family is at most
$$
                    \frac{nj\binom{2^{129}}2}{q-h}<2^{44}.
$$
Choose one $z$ attaining this bound. Every target now has more than
$2^{128}$ distinct labels $-f_T(z)$.

Take $U=H w(Y)/(Y-z)$ and $V=H/(Y-z)$ on $G$. As in the
[padded transfer](padded-deep-mca.md#a-transfer-with-an-exact-cost),
$H(f_T(Y)-f_T(z))/(Y-z)$ has degree below $k$ and is the folded
message on the indicated sites. If a polynomial of degree below $k$
represented $V$ there, clearing $Y-z$ would give an identity with
$H$ by the root bound. This contradicts $\deg H=m-1$. The perturbation
above now proves all assertions simultaneously.

## Status

The proof is written mathematics. The
[reproduction script](../../../scripts/probes/probe_mca_three_regions.py)
checks the parameter inequalities with integers and gives a small
instance with actual received rows and all-site witness coverage.
The conclusion permits low-degree descriptions on large proper subsets.
It leaves open whether such subsets are forced at the first failure.
