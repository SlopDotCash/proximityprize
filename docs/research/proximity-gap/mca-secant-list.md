# Count every secant of the MCA witnesses

Fix a code $C$ closed under extraction of affine pairs from two
distinct scalar labels. This includes every linear code. Write $n$
for its length, $t=n-e$ for the agreement floor and $M$ for the
number of MCA-bad scalars of the received pair $(u,v)$. Write
$\Lambda(a)$ for the pairs in $C^2$ simultaneously agreeing with
both rows on at least $a$ sites. Then
$$
             M\le\max\{e+1,|\Lambda(\max(0,n-2e))|\}.
$$

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaSecantList.lean)
proves this as `bad_le_max` on the actual bad set. The two examples and
the higher-degree limitation below are written proofs with
[finite controls](../../../scripts/probes/probe_mca_secant_list.py)
for the examples.

## Why use all the secants?

Choose a witnessing set $S_i$ and word $f_i$ for every bad label $i$.
With a fixed pivot, many other witnesses may give the same affine
pair. Keeping every pair of witnesses lets us use the classical
finite linear space inequality of de Bruijn and Erdős. The incidence
argument is standard. The application here keeps the cost of a single
affine family separate from the list bound.

Each two distinct points $(i,f_i),(j,f_j)$ determine one affine
family $a+Zb$. Its coefficients belong to $C$ by closure. On
$S_i\cap S_j$, subtracting the two equations gives $v=b$, then
$u=a$. Thus the family belongs to the displayed list.

If all the points lie on one family, each $S_i$ contains a site
where the pair $(a,b)$ fails to explain $(u,v)$, by badness. That
site belongs to no other $S_j$ by the same subtraction. Fix any
witness. The remaining $M-1$ witnesses need distinct sites outside
its agreement set, so $M-1\le e$. Empty and singleton sets of
labels satisfy the claim directly.

Otherwise every point lies on at least two secants. For the
point-by-family incidence matrix $D$ over the rationals,
$$
              DD^\top=\mathbf 1\mathbf 1^\top+
                        \operatorname{diag}(r_i-1),
$$
where $r_i$ counts families through point $i$. The second term is
positive definite and the first is positive semidefinite. The rows
are independent, so the number of families is at least $M$. This
rank argument is independent of the characteristic of the code.

## Two sharp obstructions on injective Reed–Solomon grids

* **One family.** Suppose $e\ge2$ and $n>k+3e$. Use $(u,v)=(0,0)$
  on $n-e-1$ sites and $(-x,1)$ on the other $e+1$ sites. A pair
  reaching $n-2e$ agreements has at least $n-3e-1\ge k$ shared zeros,
  so it must be the zero pair. This pair reaches $n-2e$ but misses
  $t$. Each exceptional $x$ gives a bad scalar $x$ witnessed by the
  zero word. Thus $M=e+1$ with list size one, ruling out even one
  plus the list size.
* **Two families.** Let $k=2$, $n=2h\ge8$, $e=h-1$. Use $(0,0)$
  on one half and $(x,1)$ on the other. Any pair with three joint
  agreements agrees twice in one half and hence is identically one
  of these two pairs. Neither reaches $h+1$. Each site $x$ gives a
  bad scalar $-x$. If $x$ lies in the first half use the word $X-x$,
  and otherwise use zero. Conversely any word with $h+1$ agreements
  is forced by two agreements in one half to be zero or $X+z$,
  and one additional agreement forces $z=-x$. Thus $M=n$, whereas
  at radius $2e-1$ the proposed bound is only $\max(h,2)=h$.

These examples also work on smooth grids of the indicated lengths.

## Fixed prize rates on smooth grids

The two-family obstruction extends to every even $k\ge2$ with
$n=k-2+2h$, $h\ge2$. For each fixed dyadic length this works on
$\mu_n$ for **all but finitely many** primes $p\equiv1\bmod n$.
In particular it applies at all four prize rates for every dyadic
length $n\ge32$, with a potentially different exceptional set at
each length. It gives no uniform size bound on those exceptions.

Set $s=k-2$. In cyclic order, split the complex roots of unity
into three consecutive blocks $C,B,A$ of sizes $s,h,h$. Set
$g=\prod_{x\in C}(X-x)$ and use received rows
$$
             (u,v)=\begin{cases}
                   (0,0)&\text{on }C\cup A,\\
                   (xg(x),g(x))&\text{on }B.
                   \end{cases}
$$
The two pairs $(0,0),(Xg,g)$ agree on $C$. Both have degree below
$k$ and each has $s+h$ agreements. At $e=h-1$ the scalar agreement
floor is $s+h+1$ and the joint floor for radius $2e-1$ is $s+3=k+1$.

**No mixed set of $k+1$ sites admits a joint pair.** Suppose a pair
$(a,b)$ fits such a set meeting both $A$ and $B$. Then $a-Xb$
vanishes on $k+1$ sites and has degree at most $k$, so $a=Xb$
and $\deg b\le s$. If $d$ sites of $C$ are absent, cancel the
$s-d$ present factors of $g$ from $b$ and $g$. The resulting
polynomials $Q,D$ have degree at most $d$ and exactly $d$,
respectively. The zeros of $D$ are the missing sites. On the
chosen $d+3$ other sites we have $Q=0$ in $A$ and $Q=D$ in $B$.

Use a fractional linear transformation of the circle to the real
line with its pole in the gap before $C$ (before $B$ if $C$ is
empty), ordered $C<B<A$. Apply the inverse substitution to both
polynomials, multiplying by the same denominator to power $d$.
The transformed $D$ still has degree $d$ since its roots are finite
in the new chart. Normalize both by its leading coefficient and
take the real part of $Q$ coefficientwise. This preserves every
required value since $D$ is now real and monic.

If the number $j$ of chosen $A$ sites exceeds $d$, then $Q=0$,
impossible on $B$. Otherwise write
$Q=R\prod_{\alpha\in A_{\rm chosen}}(\alpha-X)$, with
$\deg R\le d-j$. On the $d+3-j$ chosen $B$ sites, $R$ equals
$$
       D(X)\prod_{\alpha\in A_{\rm chosen}}(\alpha-X)^{-1}.
$$
On their entire interval this function has strictly positive
derivatives of every order. Indeed $D$ is a product of positive
increasing linear factors there and there is at least one reciprocal
factor with all derivatives positive. Repeated Rolle applied to the
difference forces a zero of the derivative of order $d-j+1$,
a contradiction.

**Specialization.** For each mixed set, a leading interpolation
coefficient in degree $k$ in at least one row is nonzero. Clear the
Vandermonde denominators. The product of one such nonzero numerator
per set is a nonzero cyclotomic integer. Exclude primes dividing
its norm or $n$. Sending a primitive root to any primitive root in
$\mathbb F_p$ now preserves all these nonvanishings. In particular
this is a finite-exception statement for each fixed $n$ without
assuming that an ordering exists in the finite field. For dyadic
$n$ there are arbitrarily large admissible primes. Given any finite
list, take an even multiple $m$ of them and any prime divisor of
$m^{n/2}+1$. The order of $m$ modulo that prime is exactly $n$.

Any pair with at least $k+1$ agreements must now equal one of the
two displayed pairs by interpolation within one block together
with $C$. Neither explains $s+h+1$ sites. For each $x\in A$ use
$z=-x$ and message $(X-x)g$. For $x\in B$ use $z=-x$ and zero.
These $2h$ distinct labels are bad, so
$$
       M\ge2h>\max\{e+1,|\Lambda(k+1)|\}=\max\{h,2\}.
$$
This refutes the improved pointwise transfer even when both heads
are needed. It does not concern bounds that maximize the list size
over other centers.

The [arc verifier](../../../scripts/probes/probe_mca_two_arcs.py)
checks all 222,704 subsets of size $k+1$ across five codes at
$p=65537$. Reversing the cyclic order or interchanging the two
heads preserves the mixed-set criterion. For the primitive roots
chosen in the verifier there are 20 mixed sets at $p=17$ and two
at $p=193$ when $n=16,k=8$. This checks that an unconditional
specialization of the mixed-set claim would be false.

## What if more than two labels lie on a small curve?

For $P(Z)=\sum_{j=0}^d f_j Z^j$ with $d\ge1$, $f_j\in C$, let
$r>d$ of the witnesses satisfy $f_i=P(i)$. Let $c$ be the number
of sites where $P(Z)=u+Zv$ as a polynomial identity. All other
sites accept at most $d$ labels. Each bad witness needs an agreement
off this core, since the first two coefficients explain the core.
Hence
$$
   r\max(1,t-c)\le d(n-c),\qquad
   c\ge n-\left\lfloor \frac{re}{r-d}\right\rfloor.
$$
If $C$ is Reed–Solomon and some higher coefficient is nonzero then
$c\le k-1$, by its roots. For $t\ge k$ this gives
$r(t-k+1)\le d(n-k+1)$. A guarantee of $k$ core sites by this
argument forces the curve to be affine.

At the four [sponsor safety bounds](mca-toric-graph.md), the
doubled-radius agreement $a=\max(0,2t-n)$ is already below $k$.
Interpolation on *one* fixed set of $a$ sites gives at least
$q^{2(k-a)}$ joint pairs. Consequently the secant theorem by itself
cannot certify any of those four cutoffs.
