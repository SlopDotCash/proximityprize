# Two rank drops improve two MCA failure witnesses

At $n=2^{30}$ on the [second named prime](../../../ArkLib/Research/ProximityGap/Frontier/_PrizeShapePrimeP30Second.lean),
the scalar budget at tolerance $2^{-128}$ is $2n=2,147,483,648$.
Each row below is a **single received pair**, at every positive width
and on every multiplicative coset of the order-$n$ subgroup.

| Rate | Errors | Distinct bad scalars at least | Excess over budget |
|---|---:|---:|---:|
| $1/2$ | **380,283,563** | 2,152,089,088 | 4,605,440 |
| $1/4$ | **553,648,128** | 2,180,820,992 | 33,337,344 |

These are written upper bounds on first failure. Both disprove the
corresponding [November integer predictions](grand-challenge-theory.md#8-conjectured-answers-and-the-precise-missing-theorems).
Section 5 proves optimality **within specified families of folds**.
Unrestricted safety at the preceding error counts remains open.

## 1. How to gain the last agreement

The [cyclic cubics](second-prime-cyclic-cubics.md) and
[planar quartet](second-prime-four-noncollinear-cubics.md)
use a small pattern of coincidences on a quotient of the grid.
Common roots make every head agree on the same extra sites. There
is a competing demand on the polynomial degree. The labels from
different points of a fiber must vary, even though the seed heads
are constant there.

Use one degree in each coordinate to vary the labels. A scalar
linear factor would make both coordinates vanish together. A
matrix of linear polynomials can instead become singular at **two**
different inputs, making two selected pairs of heads agree. Choose
the two kernel directions so neither occurs in the ordinary label
schedule. The remaining cost is that labels on different directions
can coincide. The quarter-rate construction puts common roots at
the most expensive of these collisions. All candidate collisions
can be found before choosing the roots.

The distinction from the earlier allocation arguments is precise.
The two extra sites have two owners apiece on otherwise singleton
fibers. For instance the earlier
[quarter-rate obstruction](../../../ArkLib/Research/ProximityGap/Frontier/FourHeadCommonRootObstruction.lean)
requires an injection off an exceptional set $R$ with
$3|R|+4d+5\le15s$. Excluding the singular sites gives $|R|=s,d=3s$
and left side $15s+5$. Keeping the linear matrix in the heads gives
$|R|=s-2,d=3s+1$ and left side $15s+3$.

## 2. Common construction and collision theorem

Take a generator $g$ of the order-$n$ subgroup. Write $n=ms$ with
$m=8,16$ respectively, $w=g^s$, $H_j=g^j\langle g^m\rangle$.
Thus $X^s=w^j$ on $H_j$. The dimension is $k=4s$ in both cases.
Let $h_i$ be a vector of two cubics in a variable $t$, and write
$[u,v]$ for a two-by-two determinant. Use independent vectors $U,V$,
distinct sites $a,b$ with $a^2\ne b^2$, and the monic locator $J$
of $s-2$ other sites. The actual heads are
$$
  A_i(X)=J(X)(X-a)[V,h_i(X^s)],\qquad
  B_i(X)=J(X)(X-b)[U,h_i(X^s)] .
$$
Their degrees are at most $s-2+1+3s=k-1$. Receive zero at every
root of $J$. At $a$ the map on seed values kills $U$, at $b$ it
kills $V$. Receive the common value of the indicated pair in each
case. At ordinary sites the map is invertible. Receive the value
of one chosen owner. The core of head $i$ is where both of its rows
agree with the received pair $(u,v)$.

For each foreign head $i$ at an ordinary site $x\in H_j$ with owner
$o$, set $d=h_i(w^j)-h_o(w^j)\ne0$. The schedules below have both
$[V,d]$ and $[U,d]$ nonzero. The label
$$
 z=L_c(x)=c\frac{x-a}{x-b},\qquad c=-[V,d]/[U,d]
$$
makes $A_i+zB_i$ agree with $u+zv$ at $x$ and throughout the core
of $i$. The core contains at least $k$ sites. Any polynomial of
degree below $k$ explaining $v$ on this support must coincide with
$B_i$ there by interpolation on the core. But $B_i(x)\ne v(x)$.
Thus this very support certifies a bad scalar. Other supports for
the same label cause no problem. Substitution of $X/\lambda$ transports
the construction to a coset scaled by $\lambda$. Filling additional
columns with zeros preserves nonjointness by projection.

### Bounding repetitions

A map $L_c$ is injective off its pole. Equal projective directions
give equal maps and conversely. The schedules never use the same
map twice at one input. For $c\ne c'$ the equation $L_c(x)=L_{c'}(y)$
is a fractional linear graph. The relative transformation fixes both
$a,b$. It is neither a scaling nor a scaled reciprocal, since it is
nonidentity and $a^2\ne b^2$. These exclusions survive independent
rescalings of the two input cosets to groups of roots of unity.

For input cosets of orders $N,M$ the
[graded rectangular bound](../../../ArkLib/Research/ProximityGap/Frontier/MobiusSubgroupBound.lean)
with derivative parameter $A$ bounds the intersection by
$\lfloor(A-1+N(C-1)+M(B-1))/A\rfloor$.
Here $A\le N$, $AC\le M$, $A(2A-1)<BAC$ and the characteristic
exceeds both $A$ and $A-1+N(C-1)$.

| Name | $\log_2 N$ | $\log_2 M$ | $A$ | $B$ | $C$ | Bound |
|---|---:|---:|---:|---:|---:|---:|
| $F_0$ | 30 | 30 | 1048576 | 2048 | 1024 | 3143680 |
| $F_1$ | 30 | 27 | 524288 | 4096 | 256 | 1570560 |
| $F_2$ | 27 | 27 | 262144 | 1024 | 512 | 785408 |
| $G_1$ | 30 | 26 | 419430 | 5243 | 160 | 1245762 |
| $G_2$ | 27 | 26 | 209715 | 1311 | 320 | 623361 |

A label of multiplicity $r$ loses $r-1$ from the incidence count
and contributes $\binom r2\ge r-1$ to the pairwise intersections.
The sum of the latter therefore bounds the loss.

## 3. Half rate

For $i=0,\ldots,5$ interpolate $(j+1,(j+1)^2)$ at the four points
$w^j$ for $j=i,i+1,i+2,i+3$ modulo six. At each $H_j$ for $j<6$
receive that vertex value after transformation. Exactly four heads
own the site. At each of the two remaining quotient points all six
seed values differ. Use
$$
 a=g^6,\quad b=g^{14},\quad
 U=h_0(w^6)-h_3(w^6),\quad V=h_2(w^6)-h_4(w^6),\quad
 J=\frac{X^s-w^6}{(X-a)(X-b)} .
$$
This uses every site of $H_6$ as either a common root or one of
the two singular sites. At $a$ receive heads 0 and 3, at $b$ heads
2 and 4. Divide $H_7$ among the six heads in increasing exponent
order. Give each $(s+4)/6$ sites less one for each head already
used at a singular site. Thus every core has size
$4s+(s-2)+(s+4)/6=693,458,260$.

The following table groups events by direction. A vertex entry $j/i$
means foreign head $i$ at vertex $j$. An unordered edge on $H_7$
is used when one endpoint owns the site.

| Map | Vertex events | Edges on $H_7$ |
|---:|---|---|
| 0 | 0/1, 4/0 | 01 |
| 1 | 0/2, 2/3 | 23 |
| 2 | 1/2, 5/1 | 12 |
| 3 | 1/3, 3/4 | 02, 34 |
| 4 | 2/4, 4/5 | 03, 45 |
| 5 | 3/5, 5/0 | 05 |
| 6 through 12 | none | 04, 13, 14, 15, 24, 25, 35 respectively |

The first six maps have the whole group as an upper bound on their
input domain. Each of the other seven has just $H_7$, of size $2^{27}$.
There are $12s+5s=17s$ ordinary events. Subtracting
$15F_0+42F_1+21F_2=129,612,288$ leaves **2,152,089,088** distinct
bad labels. Core plus one gives **380,283,563** errors.

## 4. Quarter rate

Let $\beta=w^2,\alpha=w^{14}$, and put
$$
 R=t-\alpha,\quad S=t+\alpha,\quad C=t^2+\beta,\quad D=t^2-\alpha,
 \qquad A=RC-\beta SD,\quad M=\beta RD-SC .
$$
The four seeds are $(0,0),(A,0),(RC,SC),(RC,\beta RD)$ in that order.
Take $a=g,b=g^3,U=h_2(w),V=h_2(w^3)$. Heads 0 and 2 alone give
zero at both singular sites. The table specifies ordinary owners
and the map numbers for foreign heads in increasing head order.

| $j$ | Owners | Maps | $j$ | Owners | Maps |
|---:|---|---|---:|---|---|
| 0 | 01 | 0,1 | 8 | 23 | 1,0 |
| 1 | 1 | 2,3,4 | 9 | 2 | 4,3,9 |
| 2 | 01 | 5,6 | 10 | 23 | 6,5 |
| 3 | 3 | 7,8,9 | 11 | 0 | 2,8,7 |
| 4 | 01 | 10,11 | 12 | 23 | 11,10 |
| 5 | 02 | 2,9 | 13 | 02 | 2,9 |
| 6 | 12 | 2,9 | 14 | 03 | 2,9 |
| 7 | 13 | 2,9 | 15 | 13 | 2,9 |

Use $s/4-2$ common roots in each of $H_1,H_3$ and $s/4+1$ in
each of $H_9,H_{11}$, excluding $a,b$. These add to $s-2$.
Each head owns six double fibers. Heads 1 and 3 have $3s/4+1$
ordinary singleton sites each. Heads 0 and 2 each have $3s/4-1$
plus the two singular sites. Every core therefore has size
$6s+(s-2)+3s/4+1=520,093,695$.

### Choosing the roots before counting events

Use the whole group for maps 2 and 9, and the relevant two-fiber
coset $H_j\cup H_{j+8}$ for each of the other ten. Omit $a,b$
throughout. Protect maps 3, 4, 7 and 8. Each of the four fibers
available for roots carries two protected maps. For each such map
flag every input on that fiber whose image occurs in the enlarged
image of any other map. Restricting the first input to this one
fiber bounds flags per fiber by
$$
  2(2G_1+9G_2)=16,203,546 < 16,777,214=s/4-2 .
$$
Use all flagged inputs as roots and fill each remaining quota in
increasing exponent order. The formula for $L_c$ is independent
of $J$ at surviving ordinary sites. Hence the chosen roots remove
every collision involving a protected map and create none.

There are $24s+9s=33s$ ordinary events. Among the remaining two full
and six smaller maps the loss is at most
$F_0+12F_1+15F_2=33,771,520$. This leaves **2,180,820,992** distinct
bad labels at **553,648,128** errors.

## 5. Why the same agreements cannot give another error

Restrict the counted labels to folds of the designated six or four
heads, of arbitrary row degrees below $4s$. Allow arbitrary received
pairs and arbitrary numbers of fresh agreements per label. At half
rate require just the four prescribed heads to agree with each other
on each of the six vertex fibers. At quarter rate require at least
$10s$ of the $12s$ specified double sites to retain their indicated
pair equality, with arbitrary omissions. No condition is imposed on
the values elsewhere.

**Claim.** At one fewer error in each row these families cannot
exceed $2n$ bad scalars. This includes heads that become collinear
or identical. The claim does not bound other decoders of the same
received pair.

Write $e$ for that smaller error count, $t=n-e$. On a head of core
size $c$ every bad support needs at least $\max(1,t-c)$ noncore
sites. Each such site supports at most one scalar on that head.
Hence a head gives at most $e+1$ labels and, if $c<t-1$, at most
$1+\lfloor e/2\rfloor$. Even one short head would leave at most
$5(e+1)+1+\lfloor e/2\rfloor$ at half rate or
$3(e+1)+1+\lfloor e/2\rfloor$ at quarter rate, both below $2n$.
Duplicate heads likewise fail. Thus we may assume distinct heads
and total core incidence $I\ge31s-2$ or $I\ge31s$, respectively.

### The missing quarter-rate equalities

The six edges $01,02,03,12,13,23$ have factors $A,C,R,S,D,M$,
respectively, evaluated at $X^s$. These have distinct simple roots
on the grid, disjoint between edges. For each vertex take the product
of its three incident factors, applied at $X^s$,
$$
 (F_0,F_1,F_2,F_3)=(ACR,ASD,CSM,RDM)(X^s),\qquad
 (\lambda_0,\lambda_1,\lambda_2,\lambda_3)=(-\beta,1,-\beta,1).
$$
Here $F_i$ denotes a polynomial, independently of the bounds in
section 2. At a shared root $x$ on edge $ij$ we have
$\lambda_i/F_i'(x)=-\lambda_j/F_j'(x)$. Cancel the derivative of
the common factor. In edge order the ratios of the two remaining
products are $\beta,-1,\beta,1/\beta,-1,\beta$.
The verifier checks this identity at every quotient root.

Let $W_i$ be either scalar coordinate of the given four heads.
For $0\le r<2s$, Lagrange interpolation of $X^rW_i$ at the $6s$
roots of $F_i$ has zero coefficient of degree $6s-1$. Thus
$$
 \sum_{F_i(x)=0}\lambda_i x^r W_i(x)/F_i'(x)=0 .
$$
Summing over $i$ cancels every retained equality. The remaining
weights $\lambda_i(W_i(x)-W_j(x))/F_i'(x)$ are supported on at
most $2s$ distinct points and have their first $2s$ moments zero.
Vandermonde inversion gives every omitted equality.

### The polynomial matrix is forced

Subtract the first head from all heads. At quarter rate each
coordinate of head 1 is divisible by $A(X^s)$. Subtract the
corresponding multiple of the first seed row. Now that heads 0
and 1 vanish, head 2 is divisible by $(CS)(X^s)$. Subtract the
corresponding multiple of the second seed row. Both multipliers
have degree at most $s-1$. The remaining head 3 vanishes on all
$6s$ incident sites, hence identically.

At half rate expand each coordinate in the basis
$X^r f_r(X^s)$ for $0\le r<s$, with $\deg f_r\le3$. Reduction modulo
$X^s-w^j$ shows that each residue retains every vertex equality.
Six scalar vertex values determine the six cubics. Quotienting by
addition of a common cubic leaves at most two parameters, since
common cubics have dimension four. The two translated seed rows
are independent by noncollinearity at $H_7$, hence span this space.

Consequently the translated heads in either case are a common
$2\times2$ polynomial matrix times the translated seed, with entry
degrees at most $s-1$.

### Counting incidences

For nonzero determinant let $q$ be the degree of the entry gcd
and $r$ the maximum degree after division. Then $q+r\le s-1$.
The primitive matrix is never zero and has rank one at no
more than $2r$ points. No three distinct seed values at any one point
are collinear. A rank-one drop can therefore increase the largest
block by at most one, since there is at most one nonsingleton block.
At a common root the maximum increase is five or three. It follows
that
$$
 I\le26s+5q+2r\le31s-5-3r\quad\text{or}\quad
 I\le28s+3q+2r\le31s-3-r ,
$$
respectively. Both contradict the requirements above.

For identically zero determinant the head values are collinear at
every site. On the union $W$ of the cores each site contributes at
most one fresh label across all heads, because all nonzero
differences from the received pair are proportional. Outside $W$
it contributes at most the number of heads. Two distinct heads
share at most $4s-1$ sites. At half rate sum
$\binom b2\ge4b-10$ over sites with $b>0$ owners. Then
$10|W|\ge4I-15(4s-1)\ge64s+7$ and $6n-5|W|<2n$.
At quarter rate use $\binom b2\ge2b-3$, giving
$3|W|\ge2I-6(4s-1)\ge38s+6$ and $4n-3|W|<2n$.

In fact at the *attained* quarter-rate count, $I\ge31s-4$ by the
same short-head test. Collinearity still fails by the last inequality
with $38s-2$ in place of $38s+6$. If $r=0$, at most one site can
lack an owner. On owned sites there are at most $16\cdot6$ projective
directions since the common scalar cancels. One unowned site contributes
at most four more labels. Thus $r=1$ is forced, as is equality in
the incidence estimate. In particular all $s-2$ common roots must
be distinct and on singleton fibers, and both determinant roots
must be distinct sites increasing incidence. This explains why the
two rank drops are needed for this pattern.

## 6. Reproduction and proof boundary

```sh
python3 -B scripts/probes/probe_mca_rank_drops.py
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PlanarQuartetOverlap.lean
```

The [finite verifier](../../../scripts/probes/probe_mca_rank_drops.py)
computes in $\mathbb Z[z]/(z^8+1)$, using $w=z^2$ at half rate
and $w=z$ at quarter rate. The cyclic values are scaled by eight
to clear denominators, which preserves all decisions. Each required
nonzero determinant has nonzero absolute norm below the named
prime, checked by three successive products with the conjugate
under $z\mapsto-z$ followed by descent to $z^2$. A zero reduction
would force the prime to divide this norm. The verifier prints the
cores, map indices and input fibers and checks all counts and the
cancellation used in section 5.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PlanarQuartetOverlap.lean)
proves the five collision bounds for subsets of the specified cosets,
the flag count per protected map from its overlap bounds, and the
two union lower bounds given the incidence and intersection data.
The seed verification, choice of roots, assembly into MCA witnesses
and restricted optimality argument are external.
