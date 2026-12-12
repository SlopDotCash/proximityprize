# Two obstructions to a uniform inverse theorem for lists

**Written results.** The list inequality in
[Conjecture S](grand-challenge-theory.md#5-the-sharp-conjecture-and-the-evidence-for-it)
fails for prime fields of polynomial size when the gap from capacity
may shrink with the length. In the counterexamples almost every scalar
centre has an exponentially large list. There is a different obstruction
even in characteristic zero. An evaluation pole outside the domain
gives exponential lists at $k+1,k+2,k+3$ agreements with a shortest
apolar generator having roots outside the proposed set. This addresses
the structural prediction behind
[Conjecture IC](surveys/2026-11-29-list-inverse-theorem.md#12-conjecture-ic).
The distinction between that prediction and the literal quantifiers
of IC is important and is explained below.

Neither obstruction locates the first failure at the named budgets.
They tell us where a proposed upper bound needs additional hypotheses.

## 1. Counting alone refutes the uniform list inequality

Write $n=2^\nu$, $k=\rho n$ for a prize rate, $N=n-k$, $t=k+r$,
$e=n-t$ and $\eta=r/n$. Conjecture S proposes absolute constants
$C,c,c_2$ giving
$$
             L(e)\le n^c 2^{c_2 H_2(\rho)/\eta}
$$
on smooth domains over primes $p>n^C$. Here $H_2$ denotes binary
entropy and $L(e)$ is the largest closed-ball list size. We test the
uniform statement, with the same constants for all gaps.

Choose an integer $a>\max(C,1)$ and take the least prime
$p\equiv 1\pmod{n^a}$. By
[Linnik's theorem on the least prime in a progression](https://arxiv.org/abs/0906.2749),
$p\le K(n^a)^A$ for absolute $K,A$. Only the existence of a polynomial
bound matters. Then $p>n^C$, $n\mid p-1$, and $\log_2 p=O(\log n)$.
Take
$$
          r=\left\lfloor\frac{n}{32\lceil\log_2 p\rceil}\right\rfloor .
$$
For sufficiently large $n$, $r\ge 1$ and $n/r=O(\log n)$. The
proposed bound is polynomial in $n$.

For a $t$-set $S$ of sites let $Z_S(X)=\prod_{x\in S}(X-x)$.
There are at most $p^r$ tuples of coefficients in degrees $k$ through
$t-1$, and all these polynomials are monic of degree $t$. In a largest
class let $Q$ be their common part in degrees $\ge k$. The polynomials
$Q-Z_S$ are distinct, have degree below $k$, and agree with the centre
$Q$ on exactly $S$. This argument works on every injective domain.
Here $\min(t,n-t)\ge n/16$, so there are at least $2^{n/16}$
choices of $S$. To see this, form $\min(t,n-t)$ disjoint pairs and
choose one element of each, then take complements if $t>n/2$. Hence
$$
              L(e)\ge \mu:=\binom nt p^{-r}\ge 2^{n/32}.
$$
This contradicts the proposed polynomial bound. Repeating a scalar
row gives the same lower bound for every positive interleaving width.
The argument uses a gap of order $1/\log p$. It leaves estimates for
fixed positive gaps and conjectures limited to a smaller error radius
untouched.

## 2. Typical centres also have large lists

On any $n$ distinct sites in $\mathbf F_p$, choose the scalar word
$w$ uniformly and independently by coordinate. For $t=k+r\ge k$,
let $X$ count polynomials of degree below $k$ agreeing with $w$
at **exactly** $t$ sites. Each exact agreement set determines its
polynomial, so $X$ is also a sum of indicators indexed by $t$-sets.
Using $\mu=\binom nt p^{-r}$ as above gives
$$
  \mathbb E X=\mu(1-1/p)^{n-t},\qquad
  \operatorname{Var} X\le\mu+2\mu^2 n/p.                         \tag{1}
$$

Indeed a fixed $t$-set allows $p^k$ assignments of its values and
the other sites must avoid the resulting interpolant. For distinct
sets $A,B$ with $i=|A\cap B|\ge k$ the joint probability of two exact
agreement sets is zero. For $i<k$ the first polynomial has $p^k$
choices and the second has $p^{k-i}$ choices to agree on the shared
sites. Dropping the requirements outside each set gives a joint
probability at most $p^{2k-i}/p^{2t-i}=p^{-2r}$. Thus
$\mathbb E X^2\le\mu+\mu^2$. Subtracting the squared mean and using
$(1-1/p)^{2(n-t)}\ge1-2n/p$ proves (1). For $p\ge4n$, the mean is
at least $3\mu/4$ and Chebyshev's inequality yields
$$
                \Pr[X<\mu/4]\le4/\mu+8n/p.                      \tag{2}
$$
In the sequence from Section 1 the right side tends to zero.

We can also quantify the absence of short descriptions in these
examples. On $G=\mu_n$ write the syndrome as
$s_i=\sum_{x\in G}x^{i+1}w(x)$, $0\le i<N$.
It is uniform in $\mathbf F_p^N$ by the rank of the Vandermonde
matrix. The form tested in the
[previous inverse study](../../../scripts/probes/list_inverse_theorem/inv_structure_detect.py)
permits arbitrary entries in the first $b$ and last $c$ positions
and a sum of grid exponentials $u_x x^i$, $x\in J\subseteq G$,
in the middle. For fixed $b,c,J$ this is a subspace of dimension
at most $\ell=b+c+|J|$. Therefore
$$
 \Pr[\text{a representation of length at most }D]
          \le (N+1)^2 2^n p^{D-N},\qquad 0\le D\le N.              \tag{3}
$$
Even for $D=N-\lceil2n/\log_2 p\rceil$ this probability is at most
$(N+1)^2 2^{-n}$ for sufficiently large $n$. Combining (2) and (3)
gives exponentially large lists with no such representation of
length $\le D$ for a fraction tending to one of the centres.
These primes need not satisfy the much stronger field size assumption
of IC. The next construction works in that regime as well.

## 3. An off-domain pole in characteristic zero and in finite fields

The idea is to replace a prescribed product by the value of the
locator at a point outside the grid. This value would usually have
too many possibilities. At the square root of a generator, a
reflection of the grid changes the value by a root of unity. The
same change also controls the value at two further points. This
uses the reciprocal symmetry behind the
[anchor constructions](reciprocal-fiber-lists.md) to impose a pole
away from the evaluation sites.

Let $n\ge32$ be dyadic and let $F$ be any field containing
$G=\mu_n$ of order $n$. Choose a generator $\theta$ of $G$, and work
temporarily over $F(\beta)$ with $\beta^2=\theta$. Then $\beta$ has
order $2n$, $\beta^n=-1$, and neither $\beta$ nor $-\beta$ is in $G$.
The reflection $x\mapsto\theta/x$ partitions $G$ into $n/2$ disjoint
pairs. For $1\le r\le3$ put $t=k+r$. If $t\le n/2$, select $t$
pairs and take one endpoint of each. If $t>n/2$, include both
endpoints of $t-n/2$ pairs and one endpoint of every remaining pair.
In either case there are $2^m$ supports, $m=\min(t,n-t)$.

Flipping a single endpoint $x$ to $\theta/x$ changes $Z_S(\beta)$
by the factor
$$
          R=\frac{\beta-\beta^2/x}{\beta-x}=-\frac{\beta}{x}.
$$
At $0$ the corresponding ratio is $R^2$, and at $-\beta$ it is
$\beta/x=-R=R^{n+1}$ since $R^n=-1$. The same power relations hold
for any sequence of flips by multiplication. All $R$ lie in
$\mu_{2n}$. Thus some family of at least
$$
                        \frac{2^m}{2n}                             \tag{4}
$$
supports has common values of $Z_S$ at all three points
$0,\beta,-\beta$. None of those values vanishes.

Use one of the following monic denominators $D(X)$, of degree $d$.

| $r$ | $D(X)$ | Field condition |
|---|---|---|
| 1 | $X-\beta$ | $\beta\in F$ |
| 1 or 2 | $X^2-\theta$ | always |
| 3 | $X(X^2-\theta)$ | always |

The members of the family have the same remainder modulo $D$.
For any one support $S_0$ put
$$
  Q=X^t+\operatorname{rem}_D(Z_{S_0}-X^t),\qquad
  w(x)=\frac{Q(x)}{D(x)},\qquad f_S=\frac{Q-Z_S}{D}.
$$
All coefficients belong to $F$ because both $D$ and $Z_{S_0}$ do.
In particular the quadratic and cubic rows require no square root
in the base field. Each $f_S$ is a polynomial of degree at most
$t-1-d<k$. The polynomials are distinct and $w-f_S=Z_S/D$
on $G$, so their agreement sets are exactly $S$. Bound (4) is
exponential at every prize rate. All constructions transport to a
multiplicative coset by scaling the variable and to positive widths
by repeating the row.

For prime fields the linear row requires $2n\mid p-1$.
At $n=2^{30}$ the two [named primes](reciprocal-fiber-lists.md) have
$v_2(p-1)=36,30$ respectively, so the linear row applies to the
first. The quadratic and cubic rows apply to both primes.

## 4. Proof that the shortest generator fails to split on the grid

Over the splitting field of $D$, write
$$
              Q/D=P+\sum_{z:D(z)=0}\frac{B_z}{X-z}.
$$
All poles are simple and $B_z=Q(z)/D'(z)\ne0$. The polynomial part
has degree $k$ and leading coefficient 1 if $d=r$, and has degree
below $k$ otherwise. Regard the syndrome as a linear functional on
homogeneous forms of degree $N-1$, evaluating on the basis
$X^iY^{N-1-i}$ to give $s_i$. Denote by $\delta_z$ evaluation at
$(z,1)$ and by $\delta_\infty$ evaluation at $(1,0)$. Then
$$
       \Phi=n\,\mathbf 1_{d=r}\delta_\infty+
                 \sum_{z:D(z)=0}\frac{n B_z}{1-z^n}\delta_z .       \tag{5}
$$
Indeed $\sum_{x\in G}x^{i+1}/(x-z)=nz^i/(1-z^n)$ for $0\le i<N$.
For $i=0$ this follows by logarithmically differentiating $X^n-1$,
and for $i>0$ by subtracting $z^i x/(x-z)$ and summing powers.
This identity also holds at $z=0$ with $z^0=1$.

There are $s=r+1$ distinct nonzero-weight evaluations in (5).
An annihilator of degree $\ell$ is a nonzero homogeneous form $A$
such that $\Phi(AB)=0$ for every $B$ of degree $N-1-\ell$.
When $\ell\le N-s$, evaluations at the $s$ points are independent
on those $B$ by interpolation. Thus $A$ must vanish at every point
in (5). Since $2s\le N$, the unique minimal generator up to scale
is the degree-$s$ product
$$
         g_1=Y^{\mathbf 1_{d=r}}\prod_{z:D(z)=0}(X-zY).
$$
It has the factor $X-\beta Y$, and hence is **not $G$-split** in
the terminology of IC, even though its degree is below the generic
degree and the list is exponential. This remains true over $F$
when the quadratic factor is irreducible, because the product is
defined over $F$ and the lower bound on degree holds over the
extension.

Any description as in (3) gives the $G$-split annihilator
$X^bY^c\prod_{x\in J}(X-xY)$, provided its degree is below $N$.
The first and last coefficients are killed by $X^bY^c$, and the
grid factors kill all anchor evaluations. Since no such annihilator
can vanish at $\beta$, every such description satisfies
$$
                     b+c+|J|\ge N-s+1=N-r.                        \tag{6}
$$
In particular no short description of this form can account for the
family. The statement persists even for some quotient descriptions.
Suppose, modulo a codeword, the centre agrees outside $E$ with
$H(X)\widetilde w(X^h)$, where $\deg H\le |E|$, $h\mid k$, and
$\widetilde w$ is a Laurent polynomial with exponents between
$-b$ and $k/h+c-1$. The product has exponents between $-hb$ and
$k+hc+|E|-1$. Such a word contributes only to the first $hb$ and
last $hc+|E|$ syndrome entries when their sum is below $N$, by
summing powers of grid elements. The exceptions add at most $|E|$
grid evaluations. Consequently (6) implies
$$
                        h(b+c)+2|E|\ge N-r                         \tag{7}
$$
also when the left side is already at least $N$.

## 5. Failure of the middle-segment test in the transfer range

For $r=1$, IC allows only $h=1$. In the linear row of Section 3
put $B=Z_S(\beta)$. Formula (5) gives
$$
                 s_i=(nB/2)\beta^i+n\,\mathbf 1_{i=N-1}.
$$
Over $\mathbf C$ every segment obtained by deleting $b$ entries
at the beginning and $c$ at the end, of remaining length $u\ge2$,
fails the [middle-segment test](../../../scripts/probes/list_inverse_theorem/inv_structure_detect.py).
Indeed this test requires a representation by at most
$\lfloor u/2\rfloor$ distinct grid exponentials. If $c>0$, or if
$c=0$ and $u\ge3$, the unaffected prefix has at least
$\lfloor u/2\rfloor+1$ entries. Vandermonde independence excludes
such a representation, because $\beta$ is outside the grid.
For $c=0,u=2$, a representation would require
$s_{N-1}=x s_{N-2}$ for some $x\in G$, giving
$$
                       B\beta^{N-2}(x-\beta)=2.                   \tag{8}
$$

The absolute field norm from $\mathbf Q(\beta)$ of each
$\beta-y$, $y\in G$, is 2. Indeed $y/\beta$ is a primitive
$2n$-th root and the cyclotomic polynomial $X^n+1$ takes value
2 at 1. Thus the two sides of (8) have absolute norms
$2^{t+1}$ and $2^n$, different because $t=k+1<n-1$.
The same argument transfers whenever $2n\mid p-1$ and
$p>(2^{t+1}+2)^n$. A vanishing of the reduction of the difference
in (8) would force $p$ to divide its nonzero integral norm, while
each complex conjugate has absolute value at most $2^{t+1}+2$.
This last size hypothesis concerns only the two-entry test. The
nonsplitting and length bounds of Section 4 require no norm transfer.

## 6. Sharp list size within the off-domain family

For the rows of Section 3 with $d=r$, fix the indicated $D$. Allow
all monic numerators $Q$ of degree $t$. Over characteristic zero,
the maximum list size $L_D$ at $t$ agreements among these centres
satisfies
$$
 \frac{2^m}{2n}\le L_D\le
 \frac{2^m}{2n}\left(1+(2n-1)
      \cos(\pi/128)^{m-n/64}\right),\qquad m=\min(t,n-t).          \tag{9}
$$
Thus (4) is sharp up to a relative error tending exponentially to
zero. This upper estimate is restricted to these denominators. It
also holds for $p>2^{n(t+1)}$ subject to the field conditions in
Section 3. The large-prime qualification is needed here for the
argument transferring equality of locator values.

Indeed $Q-Df$ is monic of degree $t$ for every polynomial $f$ of
degree below $k$. If it vanishes at $t$ grid points it must be their
locator. In particular every listed support has the same value of
$Z_S(\beta)$. Embed the cyclotomic field generated by $\beta$ into
$\mathbf C$. Equal absolute values of this product force equal
occupancies of every reflection pair. To see this, the values
$x/\beta$ run through all primitive $2n$-th roots and reflection
inverts them. The squared factors
$|\beta-x|^2=(1-x/\beta)(1-\beta/x)$ are multiplicatively independent
over the inverse pairs by
[the primitive chord theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicPrimitiveChords.lean)
($\texttt{signed\_chord\_relation\_iff}$). For the finite-field
version a difference $Z_S(\beta)-Z_{S'}(\beta)$ vanishing under
reduction has norm divisible by $p$. Every conjugate has absolute
value at most $2^{t+1}$, so under the stated bound on $p$ it must
already vanish in characteristic zero.

Only the choices within singly occupied pairs can now vary. We can
bound the largest multiplicity using $m$ such pairs. If there are
fewer, replace a double and an empty pair by two singles, choosing
one fixed orientation for each. This multiplies every locator value
at $\beta$ by the same nonzero constant and preserves coincidences.
Repeat until there are $m$ singles.

For those $m$ pairs write $R_i=-\beta/x_i$ for the flip factors from
the initial orientations. They are distinct primitive $2n$-th roots.
For each nontrivial character $\chi$ of $\mu_{2n}$, at most $n/64$ of
them can have $|\arg\chi(R_i)|<\pi/64$ with argument in $(-\pi,\pi]$.
In fact, if $\chi$ has order $q\le128$, no primitive $q$-th root is
this close to 1. If $q\ge256$, exactly $q/128$ odd residues modulo
$q$ have representatives strictly between $-q/128$ and $q/128$.
Each occurs $2n/q$ times as the exponent of a character value on
the full set of primitive $2n$-th roots, since $q$ is dyadic.
Consequently
$$
    \left|\prod_{i=1}^m\frac{1+\chi(R_i)}2\right|
              \le \cos(\pi/128)^{m-n/64}.
$$
Fourier inversion for the product of the independent binary
orientation choices gives (9). Its relative error term decays
exponentially since $m\ge n/16$. The same character calculation
counts the orientation labels in finite fields once their equality
has been transferred. It only uses the abstract cyclic group.

## What the counterexamples settle

* The uniform list inequality in Conjecture S fails. A corrected
  assertion must accommodate ordinary volume at small gaps or
  restrict its range of gaps.
* The inference from a superpolynomial list and a below-generic
  minimal generator to a $G$-split generator fails, even in
  characteristic zero. The examples also defeat the proposed
  middle-segment diagnostic in the linear row and rule out
  representations of length below (6).
* The literal short-representation clause in IC assumes a short
  representation of the specified kind before concluding splitting.
  Our examples violate that premise. The structural clause also
  needs an explicit restriction on the allowed endpoint orders.
  With unrestricted orders in the syndrome definition, $h=1$,
  $E=\varnothing$, $b=N$, $c=0$ represent every syndrome. A bound
  only on the number of exceptional fibres then provides no
  information whenever the allowed number is nonnegative.
  The examples rule out the substantive short or split versions
  described above. They do not disprove an inverse theorem restricted
  to lists close to maximal, such as the
  [majority-level theorem at $k+1$](average-involution-list.md).
