# Reading a signed Gram matrix and its sign from two axis orders

This written argument uses unequal width blocks. The
[signed factors](paley-signed-fiber.md) distinguish two orders after a
character twist involving the target difference. With the two determinants
below there is no such twist, and the two axes additionally distinguish
the sign of the Gram entry. The [common polynomial obstruction](paley-modular-jets.md)
explains a limitation of using these orders on a prescribed square.

## Two determinants on one source

Let $p$ be odd, $d=(p-1)/2$, and choose $A\subset\mathbb F_p$ of
size $2h$, $1\le h<d$. Include a further row at infinity. Use the lifts
$(u,1)$ and $(1,0)$ and the bracket $[X,u]$ given by their determinant.
Write $V_j$ for the matrix of homogeneous monomials of degree $j-1$
on these lifts. At a finite label its row is $(1,u,\ldots,u^{j-1})$.
Choose any signs $w_u$ on $A$ and set $w_\infty=\epsilon=\pm1$. Define
$$
 H_\epsilon(X,Y)=\det\left[
   \operatorname{diag}([X,u]^{d-1})V_{h+1}\ \middle|\
   \operatorname{diag}(w_u[Y,u]^d)V_h
 \right].
$$
Each determinant has bidegree $((d-1)(h+1),dh)$.

At **distinct finite exterior** labels $t,s$ put
$$
 G=\sum_{u\in A}w_u\chi((t-u)(s-u)),\qquad
 r_\epsilon=(|G+\epsilon|-1)/2.
$$
The exact orders at $X=t$ holding $Y=s$ and at $Y=s$ holding $X=t$ are
$$
  \operatorname{ord}_X H_\epsilon=r_\epsilon(r_\epsilon+1),
  \qquad \operatorname{ord}_Y H_\epsilon=r_\epsilon^2.          \tag{1}
$$
Consequently the $X$ order of $H_+/H_-$ is $G$, its $Y$ order is
$G-\operatorname{sgn}(G)$, and their difference is $\operatorname{sgn}(G)$.
These formulas include $G=0$. The construction uses the same two biforms
for every ordered exterior pair.

## Proof of the orders

Use local root coordinates $T+xS,S+yT$, where $T(u)=[t,u]$ and
$S(u)=[s,u]$. Set $z=T(u)/S(u)$ for each row. These are distinct,
finite, nonzero elements, with $z=1$ at infinity. Change the monomial
bases to powers of $T,S$ and divide each row by $T^{d-1}S^h$. The two
blocks on that row become
$$
 (1+x/z)^{d-1}(1,z,\ldots,z^h),\qquad
 \sigma_z(1+yz)^d(z,\ldots,z^h),\qquad
 \sigma_z=w_u\chi(T(u)S(u)).
$$
Here $\sum_z\sigma_z=G+\epsilon$, so for $r=r_\epsilon$ the majority
has $h+1+r$ rows and the minority $h-r$.

For $y$ alone expand the second block in powers of $z$. A determinant
term must select distinct exponents inside that block. If $q$ exponents
exceed $h$, the columns on the majority span at most $h+1+q$
dimensions. Thus $q\ge r$. The cost in powers of $y$ is the increase
in the exponent sum from the initial $1,\ldots,h$. It is at least
$q^2$ and the unique minimizing set at $q=r$ replaces the largest $r$
exponents by $h+1,\ldots,h+r$.

For $x$ alone expand the first block. If $q$ exponents become negative,
again $q\ge r$. If zero is missing then the majority dimension is at
most $h+q$, requiring $q\ge r+1$, with cost at least $(r+1)^2$.
If zero is retained the cost is at least $q(q+1)$, attained at $q=r$
by replacing $1,\ldots,r$ by $-r,\ldots,-1$. Cost now means the
decrease from the initial exponent sum.

For each minimizing set the selected columns are independent. A dependence
on the majority gives two polynomials agreeing there after absorbing the
majority sign and, for the $x$ calculation, multiplying both sides by
$z^r$. Their degrees are at most $h+r$, so they agree identically.
Before the monomial shift the common support is $1,\ldots,h-r$
for $y$ or $r+1,\ldots,h$ for $x$. The $h-r$ minority zeros force
the common polynomial to vanish, since the characteristic is odd
and the sites are nonzero.

Finally the scalar coefficient after summing the assignments of the
selected exponents is a binomial minor, up to sign. Unchanged columns
contribute a triangular block of diagonal ones. The remaining determinant is
$\det(\binom D{r+i-j})_{0\le i,j<b}$, possibly transposed, with
$(D,b)=(d,r)$ for $y$ and $(d-1,r+1)$ for $x$. A size zero determinant
is one. For $u=r+i$ multiply row $i$ by $u!(D-u+b-1)!/D!$. These are
units since $r\le D$ and $D+b-1, r+b-1<p$. The resulting columns are
the values of the degree at most $b-1$ polynomials
$$
 u^{\underline{j}}(D-u+b-1)^{\underline{b-1-j}}
$$
using falling factorials. At $u=0,\ldots,b-1$ the matrix is triangular
with nonzero diagonal. Thus the columns form a basis, also invertible at
$r,\ldots,r+b-1$. This proves (1).

## A limit of prescribed contacts

Take finite disjoint $A,B$ as in the [modular construction](paley-modular-jets.md),
with label set $A\cup B$ and jet length $L\ge2h+2$. Replace each
finite row power by $F(X-u)/(X-u)$ in the first block and $F(Y-u)$
in the second, homogenizing to the same degrees. Keep the infinity row
unchanged. At $t,s\in B$ the prescribed jets give the two expansions
above with $\sigma_z=w_u F(t-u)F(s-u)$, after rescaling finite rows,
up to terms of order at least $L$ in the varying coordinate. One may
substitute the local homogeneous coordinate since its affine denominator
is a unit at the base point.

Indeed a term using $k\ge1$ error columns has cost at least $kL$.
The other columns must supply at least $\max(0,r-k)$ new exponents
outside $[0,h]$ by the same majority dimension count. Their cost is
at least $\max(0,r-k)^2$, since even allowing arbitrary omitted columns
cannot lower the expense of moving that many distinct exponents beyond
the endpoint. Thus the total exceeds $r(r+1)$ when $L\ge2h+2$.
The leading orders still recover the prescribed table.

In particular the fake all-positive cut passes these simultaneous local
order identities for every source signing, has zero second singular value,
and retains the field-valued complete moments described there. This
rules out deriving sparse cancellation from that collection of tests alone.
The construction fails ternarity on the full field and does not assert
the unmodified global factor identities of the genuine determinants.

The [direct determinant probe](../../../scripts/probes/probe_paley_untwisted_orders.py)
checks both axes for every source signing, infinity sign and ordered distinct
exterior pair on one source at each prime 5, 7, 11 and 13. It verified
48, 192, 1344 and 5376 cases respectively.
