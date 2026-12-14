# Why the first refinement of the fibers gives no new challenges

The [concurrent lines construction](mca-concurrent-lines.md) has
a particularly large list of folded messages. A calculation of
its size assumes that after removing a fixed factor the message
is constant on every fiber of $X^m$. That is a serious restriction.
What happens if a message can choose different values on the
two halves of every fiber, even after we allow poles in the
normalization?

**The count stays exactly the same.** At the BLS scalar prime
a split polynomial satisfying four evaluation conditions and
two missing coefficient conditions has a hidden symmetry. It
descends through squaring. This note gives the precise hypotheses
and a computer-assisted proof. It also gives a test on the roots
of every remaining competing message.

## 1. Two reflections

Here is the idea that makes the symmetry visible. Knowing the
sum and the reciprocal sum of the roots gives two equations in
the additive group. Knowing the ratios of the values at opposite
poles gives two equations in the multiplicative group. They
look like four unrelated equations. Reflect the roots through
the real axis and then through a diagonal, using exponent
arithmetic in the finite field. The equations become **the same
pair of congruences applied twice**. If one component is absent,
the other is divisible by two. If both are present, they have
to be large.

This last possibility looks difficult until we ask what is
left over after paying for two large components. The symmetric
part is now small. Squaring the roots measures that part by a
third congruence. It forces an equality of integer occupancies,
which in turn gives 63 parity conditions on each of our original
vectors. These conditions suffice to finish the argument.

The useful distinction from the [joint profile calculation](mca-profile-concentration.md)
is the order of the tests. There we control the real size
of a product profile directly. Here we test the *complementary*
part only when the first test leaves too much freedom. The
calculation does not assume that complex identities can be
recovered from arbitrary products in the finite field.

## 2. Statement at order 512

Let $p$ be the BLS scalar prime, $\omega=7^{(p-1)/512}$,
$\zeta=\omega^2$, $i=\omega^{128}$ and $R(z)=(1-z)/(1+z)$.
Write $L$ for the monic locator of any subset
$T\subseteq\mu_{512}\setminus\mu_4$. Suppose that
$$
  \sum_{z\in T}z=\sum_{z\in T}z^{-1}=0,\qquad
  L(1)=L(-1),\qquad L(i)=L(-i).
$$
For the remaining condition take either $\lambda=1$ or
$\lambda=R(\zeta^a)^2$ for some $1\le a\le63$. Require
$$
               \frac{L(1)L(-1)}{L(i)L(-i)}\in\lambda\mu_4.       \tag{1}
$$
Then **$T=-T$**. No cardinality or density assumption is needed.

### The three arithmetic facts

Put $M=(p-1)/4$. Use the following rows on $1\le j\le127$.
$$
      A_j=\omega^j+\omega^{-j}\pmod p,\qquad
      B_j=\log_7 R(\omega^j)\pmod{p-1}.
$$
Let $\Lambda$ be the integral kernel of $A$ modulo $p$ and $B$
modulo $M$ simultaneously. In the table an exclusion means that
the specified lattice has no nonzero vector of squared norm
at most the given bound.

| Lattice | Dimension | Bound | Nodes visited |
|---|---:|---:|---:|
| Kernel of $(B_{2j})_{1\le j\le63}$ modulo $M$ | 63 | 524 | 14,369,141 |
| $\Lambda$ | 127 | 127 | 671,240,915 |
| $\Lambda$ with $u_j\equiv u_{128-j}\pmod 2$ | 127 | 254 | 713,278,541 |

The [verification](#5-verification) below uses a complete
basis for each lattice. In particular these are minimum bounds,
independent of the success of any heuristic basis reduction.

### From pole ratios to the same kernel twice

Use subscripts modulo 512. Put $t_j=1_{\omega^j\in T}$ and
$s_j=t_j-t_{j+256}$. The four bits in orbit $j$ are
$$
        (a_j,b_j,c_j,d_j)=(t_j,t_{256+j},t_{256-j},t_{-j}).
$$
Use the coordinates
$$
\begin{aligned}
  u_j&=s_j-s_{256-j}, & v_{128-j}&=s_j+s_{256-j},\\
  x_j&=a_j+b_j+c_j+d_j-2.
\end{aligned}
$$
The additive equations, added together, give $A u=0$. The
ratio $L(1)/L(-1)$ is the product of $R(z)$ up to sign.
Since $R(-z)=R(z)^{-1}$ and $R(z^{-1})=-R(z)$ this gives
$B u=0$ **modulo $2M$**. Apply the very same two arguments
to $T/i$, whose $j$th difference is $s_{128+j}+s_{128-j}=v_j$.
Thus both $u,v$ satisfy the two congruences, with the stronger
modulus on the logarithm.

There are two more elementary constraints.
$$
\begin{aligned}
 u_j&\equiv v_{128-j}\equiv x_j\pmod2,\\
 \|u\|^2+\|v\|^2+\|x\|^2&\le508.
\end{aligned}                                                    \tag{2}
$$
Indeed in each orbit the three squares, together with
$(a_j+b_j-c_j-d_j)^2$, sum to four by the Hadamard identity.
If either reflection vector is zero then the other is even.
Its half lies in $\Lambda$ and has squared norm at most 127,
so it too is zero.

### A conditional test on the symmetric component

Suppose both vectors are nonzero. Then each has squared norm
at least 128, leaving $\|x\|^2\le252$. Taking the product of
$R(z^2)$ over $T$ gives the left side of (1) up to sign.
In an orbit the root squares are $\zeta^j,\zeta^{-j}$, each
twice before selection. The contribution is $R(\zeta^j)^{x_j+2}$
up to sign. Now $R(\zeta^{128-j})=-R(\zeta^j)^{-1}$ and
$R(\zeta^{64})\in\mu_4$. Thus for $1\le j\le63$
$$
 y_j=x_j-x_{128-j}-e_j,\qquad
    e_j=\begin{cases}
           2&\text{at the marked index }a,\\
           0&\text{otherwise}
         \end{cases}
$$
satisfies $\sum B_{2j}y_j=0\bmod M$. Use all $e_j=0$ when
$\lambda=1$. The differences before correction have squared
norm at most $2\|x\|^2$. Changing one entry $d$ to $d-2$
costs $4-4d\le20$ since $|d|\le4$. Hence
$$
                         \|y\|^2\le504+20=524.
$$
The first exclusion gives $y=0$. The correction is even.
Consequently $x_j\equiv x_{128-j}\pmod2$, giving exactly the
63 parity conditions for each of $u,v$ by (2). At least one
of them has squared norm at most 254. This contradicts the
third exclusion. Both vectors must vanish, and then $s_j=0$
at every index. This proves the claim.

## 3. Applying the symmetry without prescribing a common factor

Use $m=2^{22}$, $n=256m$, $k=128m$, $g=2453$, $Y=X^m$,
$Z=X^{m/2}$ and $\rho=\zeta^{32}$. Take the received pair
of [the concurrent construction](mca-concurrent-lines.md#2-one-scale-per-group)
in its original chart. Write $J$ for the locator of the $g-1$
moved zeros on the poles and $K$ for that of the $g$ holes over
$\rho$. Thus $H=(Y-\rho)J/K$. No condition on the placement
of these sites within the fibers is needed.

For an arbitrary polynomial $Q$ of degree below $k$ consider
$$
        V=\frac{KQ}{J},\qquad
        F_Q=(Y-\rho)L_{T_*}(Y)-D(Y)V,\qquad D(Y)=Y(Y^2-1).
$$
Here $F_Q$ is always a polynomial since $J$ divides $D(Y)$.
Its degree is $132m$ and its leading coefficient is one.
The hypotheses in this section are that $Q$ gives at least
$132m-1+g$ hits at a **finite nonzero** challenge and that
$V\in\mathbb F_p(Z)$. Equivalently $Q/H$ belongs to that field.

Any finite pole of $V$ would lie among the $g-1$ nonzero roots
of $J$ and would bring with it an entire orbit of $m/2$ poles.
Thus $V=W_0(Z)$ with $W_0$ polynomial of degree at most 256.
In particular $J\mid Q$ and $K\mid W_0(Z)$. At a pole of the
construction outside $J$ the normalized message $Q/H$ is
constant on each half-fiber. At most one group per half can
contribute hits, by the distinct scales. Grant the entire
shifted group and all unused sites as well. There are at most
$5g+1802<m/2$ hits outside the ordinary region.

The $g$ holes are all roots of $F_Q$, regardless of agreement
there. Away from the three special fibers the ordinary hits
are exactly its grid roots. The common zeros over $\rho$ are
ordinary hits just when they are roots of $F_Q$. All $g-1$
moved zeros are hits and none are roots of $F_Q$, since $W_0$
is polynomial and the pole values of $L_{T_*}$ are nonzero.
So the number of distinct grid roots is the ordinary hit
count **plus one**. This is greater than $132m-m/2$.
The roots come in whole half-fibers. Therefore
$$
   P(Z)=(Z^2-\rho)L_{T_*}(Z^2)-D(Z^2)W_0(Z)
$$
has all 264 roots distinct in $\mu_{512}\setminus\mu_4$.

The coefficients of $Z$ and $Z^{263}$ vanish, giving zero
inverse sum and sum since $P(0)=-\rho L_{T_*}(0)\ne0$. At the poles $P(1)=P(-1)$ and
$P(i)=P(-i)$. By the [phase identities](mca-phase-collisions.md#three-levels-of-identification),
$L_{T_*}(1)/L_{T_*}(-1)$ is a fourth root of unity. Thus
(1) holds with the mark $a=32$. The theorem forces $P$ even.
Since $D(Z^2)$ is even and nonzero, $W_0$ is even as well.
Finally $K\mid W_0(Z)$ forces the descended polynomial in $Y$
to vanish at $\rho$. Cancelling gives
$$
             W_0(Z)=(Y-\rho)q(Y),\qquad Q=Hq(Y),\quad \deg q\le127 .
$$

This is the desired descent. In the [projective count](mca-concurrent-lines.md#3-a-converse-for-the-constructed-pair)
the exceptional labels zero and infinity were already counted.
Every other label with the stated symmetry is now one of the
original projected values. The same proof works for the
[translated version](mca-shifted-products.md#the-transfer) whenever the
normalized group responses at the selected challenge are distinct
on each pole. It uses only their distinctness there, the old
pole ratio, and the placement counts.

## 4. Every remaining competitor is far from a union of half-fibers

Here is a quantitative version for messages without an assumed
symmetry. Use the same pair at a finite nonzero challenge and let
$W$ be the set of grid roots of $F_Q$ away from the two poles.
For a qualifying $Q$ one of the following holds.

* $Q=Hq(Y)$ with $\deg q\le127$.
* $W$ differs from **every** union of half-fibers on at least
  $8,388,610$ sites. With the placement below the bound is
  **14,639,389**.

A half-fiber here is a fiber of $Z$ on the grid. To get the second
bound, order each of the two halves of each pole by a generator
$\xi$ of $\mu_{m/2}$. Concatenate the halves at each pole, and place
its groups consecutively before the moved zeros and unused sites.
At most one group per pole splits across the join. This choice
preserves all counts in the construction.

### Rotation comparison

Take a message outside the first alternative. By Section 3 its
rational function $V$ has orbit length $t>1$ under $X\mapsto\xi X$.
Write $V=C/B$ in lowest terms. Then $c=\deg B$ is precisely the
number of missed moved zeros, $c\le2452$, and $\deg C\le128m+c$.
Denote by $z$ the hits outside the ordinary region. Counting
holes as before gives
$$
             |W|-1-c+z\ge132m-1+g.
$$
For any integer $h$ with $t\nmid h$, the polynomial
$$
     C(\xi^h X)B(X)-C(X)B(\xi^h X)
$$
is nonzero and has at most $128m+2c-2$ distinct nonzero roots.
Its constant term cancels. The possible term of degree $128m+2c$
also cancels since $\xi^{128m}=1$. Every pair of sites in $W$
related by that rotation supplies a root, since $V$ has a common
prescribed value along each such orbit. In addition, two hits
in the same pole group related by the rotation supply a root.
Indeed $V=(Y-\rho)Q/H$ is constant on these hits. The groups avoid all moved zeros and hence the zeros of $B$.
The two sources of roots are disjoint.

Fix any union of half-fibers $U$ and let $E=W\mathbin\triangle U$,
$e=|E|$. We may omit the pole half-fibers from $U$, which
only reduces the distance. Put $C_S(h)=|S\cap\xi^h S|$ for any
set $S$. Toggling membership on an invariant set preserves the
size of the symmetric difference with a rotation. Hence
$e-C_E(h)=|W|-C_W(h)$. With $X_j$ the pole group hit sets, the
root count gives
$$
   e\ \ge\ 4m+g+2-c-z+C_E(h)+\sum_j C_{X_j}(h).                  \tag{3}
$$
Taking $h=1$, using $z\le2m+1$ and dropping overlaps gives $2m+2$.

### One window for the roots and the pole groups

Put $x=\sum_j |X_j|$. Then $z\le x+g+1802$ and the constant
term in (3) is at least $b-x$ with $b=16,772,964$.
If $t<140$, then $t\le128$ since $t$ is a power of two.
At any half of a pole there are at most $t$ normalized values
at regular sites, each hitting at most one group. Thus
$x\le4tg$ and $b-x\ge15,517,028$.

Otherwise take $L=140$ and average (3) over the $L(L-1)$ ordered
differences of distinct integers from $0$ through $L-1$.
For any $S$, count the multiplicities of sites in the $L$
translates $\xi^a S$. Summing their squares gives
$L|S|+\sum_{a\ne b'}C_S(a-b')$. For $E$ there are at most
$N=254m$ possible sites. For the pole groups keep the group
index as part of the site. There are at most
$$
             D_0=3418g+3420(L-1)=8,859,734
$$
possible tagged sites, by the consecutive placement. Each
interval grows by at most $L-1$ and there are at most 3420
intervals. Cauchy–Schwarz on the two multiplicity lists gives
$$
   e\ \ge\ \frac{L-1}{L}b + \frac{e^2}{N}+\frac{x^2}{D_0}-x
      \ \ge\ \frac{139}{140}b+\frac{e^2}{N}-\frac{D_0}{4}.
$$
The last inequality is impossible for $e\le14,639,388$.
Indeed $e-e^2/N$ increases on that interval and at the right
endpoint the violation multiplied by $560N$ is $311,219,532,544$.
This proves the stated bound.

## A coefficient interval that cannot help

The same exact count even allows a long interval of arbitrary
coefficients. Suppose
$$
                    Q=Q_0+X^u P(X),\qquad u\ge0
$$
with both messages of degree below $k$. Either of these conditions
suffices to force $Q=Hq(Y)$ for any qualifying message in Section 3.

| Condition on the starting message | Allowed degree of $P$ |
|---|---:|
| $Q_0/H\in\mathbb F_p(Y)$ | $278,921,215$ |
| $Q_0/H\in\mathbb F_p(Z)$ | $276,824,063$ |

The interval may start anywhere. The error term need not vanish
at any of the prescribed zeros. The proof in the first row uses
no lattice minimum.

Let $\mu_h$ be the rotation stabilizer of $F_Q$ in $\mu_m$ and
write $r=m/h$. For either $s=1$ or $s=2$, assume $r>s$. Write
$B_s$ for the width, largest exponent minus smallest, of the
nonzero terms in $F_Q$ with exponent **not divisible by $m/s$**.
The terms exist by the stabilizer assumption. In the corresponding
row of the table only the perturbation contributes to them, through
$-X^u(D(Y)/J)KP$. Since $D(Y)/J$ is divisible by $X^m$, this gives
$$
                         B_s\le2m+1+\deg P.                      \tag{4}
$$
As in Section 4 let $w=|W|$, $z$ count exceptional hits and $c$
count missed moved zeros. At regular sites of each pole there
are at most $r$ normalized message values, since $V$ has the
same stabilizer. Thus
$$
             z\le\min(2m+1,(2r+1)g+1802),\qquad
             w\ge132m+g+c-z.                                    \tag{5}
$$

**Many rotations.** For every nonstabilizing $\eta\in\mu_{m/s}$
the difference $F_Q(\eta X)-F_Q(X)$ has at most $B_s$ nonzero
roots. On the two poles it has at least $2m-2c$, by their fixed
values away from the missed moved zeros. Off the poles it has
at least $|W\cap\eta W|$ more. Average over the rotations.
Over the full group the average intersection is the sum of
squares of orbit counts divided by the orbit size, at least
$w^2/(254m)$. The stabilizer contributes $w$ with frequency
$s/r$. Therefore
$$
      B_s-2m\ge -2c+w\frac{w/(254m)-s/r}{1-s/r}.
$$
Here are lower bounds in thousandths of $m$, rounded down.
Use the right endpoint of each range for the upper bound on $z$
in (5), the left endpoint in $s/r$, and $c\le2452$ in $-2c$.

| $r$ | $s=1$ | $s=2$ |
|---|---:|---:|
| 64 | 67,512 | 66,473 |
| 128 through 512 | 67,476 | 66,969 |
| 1024 | 67,295 | 67,233 |
| 2048 and larger | 66,503 | 66,472 |

Each entry contradicts (4) in its column.

**Few rotations.** For $2\le r\le32$, put $F_Q=R_0(X^h)$.
By (5), fewer than $2h$ roots of $F_Q$ are missing from $W$,
counting multiplicity. Thus at most one root of $R_0$ is
unaccounted for by distinct grid roots. The constant term
$-\rho L_{T_*}(0)$ belongs to $\mu_{256}$, so that last root
also lies in $\mu_{256r}$, possibly duplicating a root.

Let $j_0,j_1$ be the first and last odd exponents of $R_0$.
They exist by maximality of $h$. All odd exponents contribute
to the width in (4), since $r/s$ is even. Even the weaker
bound $(j_1-j_0)h\le125m$ is impossible. In fact Newton's
identities, applied at both ends of this degree-$132r$ polynomial,
give vanishing odd root moments for
$$
                  -j_0<\ell<132r-j_1.
$$
For example, in the recursion from the top an odd-index
coefficient is zero and every even-index term multiplies a
previous odd power sum. This gives at least $7r/2-1$ distinct
odd residues modulo $256r$.

Fix a primitive $256r$th root $\theta$ in the field and write
$t_j$ for the multiplicity of $\theta^j$. Put $d=128r$ and form
the **integer** polynomial
$$
           S(U)=\sum_{j=0}^{d-1}(t_j-t_{j+d})U^j.
$$
It is nonzero since otherwise $R_0$ is even. Multiplication by
$S$ modulo $U^d+1$ has nonzero integer determinant, by
irreducibility over the rationals (translate by one and apply
Eisenstein at two). Modulo $p$ it is diagonal in evaluation at
the odd powers of $\theta$ with at least $7r/2-1$ zero entries.
Thus $p^{7r/2-1}$ divides the determinant by integral Smith
normal form. Every column is a signed cyclic shift of the
coefficient vector and has squared length at most $132r+2$,
allowing for the duplicate. Hadamard's inequality would give
$$
                     p^{7r/2-1}\le(132r+2)^{64r}.
$$
The [integer check](../../../scripts/probes/probe_mca_rotation_width.py)
disproves this at all five values of $r$. This proves $r\le s$.

For $r=2$ apply Section 3. For $r=1$ the same pole argument
immediately makes $V$ a polynomial in $Y$, and the holes force
the factor $Y-\rho$. Thus both rows of the table follow.

## The same conclusion for exact source supports

At **520,091,245 errors** the [source replacement argument](https://github.com/SlopDotCash/proximityprize/blob/1fc3255961b8834c5a2b57cd2387414d826c3d40/docs/research/proximity-gap/mca-quotient-choice.md)
uses a different arrangement. For its chosen pair and labels,
either of the coefficient intervals above can replace its
restriction to $Hq(Y)$. In particular the conclusions about the
1,116 and 8,657 designated labels continue to follow from that
argument under these relaxed restrictions.

Here are all the changes needed for the descent. The target
is $132m-1+2452$. There are 1,388 moved zeros and 1,389 holes,
so $\deg K-\deg J=1$ as before. The reference is a balanced
131-point locator in a single phase. At every fixed label the
regular translated groups on each pole have distinct normalized
values because their translations differ. Regardless of how often
other tests match, count all 2,448 filler sites and 2,773 tests.
The exceptional bound becomes
$$
   z\le\min(2m+1,2r\cdot2452+2448+2773),\qquad c\le1388 .
$$
For $r=2$ it gives $z<m/2$, so Section 3 works with the same
mark. It also works at label zero since the translations
still differ there. For $r\ge4$ the two numerical tests in
the coefficient argument pass with these substitutions, as
checked in the second run of the width verifier. Consequently
every allowed source replacement is already of the required
quotient form. This implication only uses the written construction
at the cited revision. It does not verify the subsequent
characteristic argument independently.

## Comparing fragmented witnesses

An additional way to use the three lattice tests is to compare
two locators whose pole values need not have any particular
symmetry. The following observation applies even to multisets.
Let $\delta$ record the differences of the multiplicities
of two multisets on $\mu_{512}\setminus\mu_4$ with identical
forward and inverse first moments, and identical nonzero
locator values on $\mu_4$. If $\sum\delta_j^2\le127$, then
$\delta_j=\delta_{j+256}$ at every index.

Indeed take the four orbit entries of $\delta$ in Section 2,
but use their sum for $x_j$ without subtracting two. The
congruences hold by division of the two products, with no
mark. Now the four squares sum to four times the sum of the
squares of the entries. This still gives (2). In the case
where both reflection vectors are nonzero the uncorrected
difference has squared norm at most 504, so the same argument
applies.

There is a way to obtain just such a comparison **without**
assuming that either individual message has any rotational
symmetry. Return to the pair of Section 3 and consider two
qualifying messages. Suppose their sets $W_1,W_2$ from Section 4
have the same partially occupied half-fibers, with exactly
the same occupied sites there. Their complete half-fibers
may differ arbitrarily. Then
$$
                          F_1/F_2\in\mathbb F_p(Z).              \tag{6}
$$

To prove this, remove the simple locators of $W_j$ from $F_j$
leaving residuals $P_j$ of degree
$e_j\le 2m-2452-c_j$ by the hit count. The quotient of the
removed locators is already invariant under rotation by $\xi$.
Hence the difference from one of
$$
             \frac{F_1(\xi X)F_2(X)}{F_1(X)F_2(\xi X)}
$$
has a numerator of degree at most $e_1+e_2$ after cancellation.
It vanishes to order at least $m+1$ at both zero and infinity.
Indeed $F_j$ has no terms of positive degree below $m$ and
no terms of codegree strictly between 0 and $m$, since $J$
divides $Y^2-1$. The terms at the two boundaries are themselves
rotation invariant. At the poles the displayed ratio equals
one except at possibly $2(c_1+c_2)$ sites. Thus the number of
zeros including infinity is at least $4m+2-2(c_1+c_2)>e_1+e_2$,
since $c_1+c_2\le4904$. The ratio is identically one, proving (6).

Write $F_1/F_2=T_1(Z)/T_2(Z)$ in lowest terms with both
polynomials monic. Their degrees coincide. On every pole
half-fiber both original polynomials have the prescribed nonzero
value at some common site, so the two $T_j$ have the same
nonzero evaluations at the four poles. The ratio is one
through the first order at zero and infinity in the $Z$
coordinate, because $F_1/F_2$ is one through order $m-1$
at both ends in $X$. This gives equal forward and inverse
first moments. Therefore if all roots of the reduced $T_j$ are
on the order-512 grid and the squared multiplicity difference
is at most 127, the comparison just proved gives
$F_1/F_2\in\mathbb F_p(Y)$. The fragment identity (6) has no
such extra hypotheses. Off-grid residuals, larger differences,
and the number of distinct fragment patterns remain open.

## 5. Verification

From the repository root, with a C++17 compiler, run

```sh
uv run --no-project --python 3.12 --with python-flint python -B scripts/probes/probe_mca_half_turn.py
uv run --no-project --python 3.12 --with python-flint python -B scripts/probes/probe_mca_rotation_width.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaHalfTurn.lean
```

The [replay](../../../scripts/probes/probe_mca_half_turn.py)
treats the [logarithms and bases](../../../scripts/probes/probe_mca_half_turn.json)
as untrusted. It checks primality and the generator by the full
factorization of $p-1$, and exponentiates every proposed logarithm.
For each kernel it checks membership of every row and computes
the determinant. A single log row $b$ has index $M/\gcd(M,b_1,\ldots)$.
The additive row multiplies that index by $p$ since it is nonzero
and $p$ is coprime to $M$. The parity map on the joint basis
has binary rank 63, so the last index is a further factor $2^{63}$.

The [rational bounds](../../../scripts/probes/probe_mu256_joint_transfer.py)
use the row Gram matrix $G$. A coefficient $z_j$ of any vector
in a ball of squared radius $R$ satisfies
$z_j^2\le R(G^{-1})_{jj}$. The program rounds the squared
Gram–Schmidt lengths down and encloses the error from rounding
the off-diagonal coefficients by the sum of the absolute values
of the already chosen integers, in the scaled units. The
[integer traversal](../../../scripts/probes/probe_mu256_joint_transfer.cpp)
therefore searches a superset, up to sign. It corrects the
square-root estimate by integer comparisons.

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaHalfTurn.lean)
separates the orbit estimate, the marked correction, the
implication from the short-vector tests to antipodal symmetry and
the polynomial cancellation. The difference vector there includes
both orders of every pair, hence the bound $1048$. The field
congruences, the application to the received pair and the rotation and
coefficient arguments are written proofs with integer checks. The three enumerations are external
computations. The distance bound leaves open messages with highly
fragmented agreements, as well as other received pairs.
