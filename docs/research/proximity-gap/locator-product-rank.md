# Product rank at combined dimension 132

At half rate on an injective grid of length $n=2^{30}$ over the BLS
scalar field, mark $A=549453955$ agreements per message with a common
received word. Set $D=2^{29}-1$, $e=n-A=524287869$, and
$g=A-D=12583044$. Suppose the list of distinct messages exceeds
$$
 B=\lfloor p_{\rm BLS}/2^{128}\rfloor
  =154095187621958656428822154526901524485.
$$
Translate the messages and received word by the first message.
Let $U$ be the linear span of the translated messages and $V$ the
linear span of the monic locators of the complements of the marked sets.
Write $r=\dim U$, $s=\dim V-1$. These are the two affine dimensions.
Let $UV$ denote the span of the ordinary polynomial products and
$P=\dim UV$.

**If $r+s=132$, then $133\le P\le203$.** The
[overlap bound](overlapping-sublists.md) already requires $r+s\ge132$
and, at equality, $60\le r\le72$. At the balanced split the new upper
bound requires at least 4219 independent relations among the 4422
products of basis elements.

The statement holds for every choice of the marks. At positive finite
interleaving width use the dimensions and products after packing with
powers of a transcendental over the base field, working over the resulting
rational function field. Packing preserves all hits and distinctness,
leaves $s$ unchanged and cannot increase the message dimension. Thus if
the original dimensions sum to 132, the packed dimensions agree with
them by the same overlap bound. This written argument leaves larger
dimension sums and the unrestricted first failure open.

## Simultaneous diagonal conditions

Work over any field $F$, with $D<A\le n$ and $M\ge2$ distinct
translated messages $f_i$ of degree at most $D$. Let $L_i$ be the monic
locators of degree $e$. If $Y$ represents the translated received word
and $Z$ is the monic grid vanisher, the linear map
$$
 H(L)=YL\bmod Z\quad(L\in V)
$$
satisfies $H(L_i)=f_i L_i$. The two sides agree on the grid and
$D+e<n$. In particular $\deg H(L)\le D+e$ throughout $V$.

For $a\ge0$ let $W_a(U,V)$ consist of the tensors in
$U^{\otimes a}\otimes V$, viewed as polynomials in
$X_1,\ldots,X_a,T$, symmetric in the first $a$ variables and zero
on every diagonal $X_j=T$. Thus $W_0=V$. We claim
$$
 M\le\sum_{a=0}^s\dim W_a(U,V).                                      \tag{1}
$$
Filter functions on the labels by the spans $E_a$ of
$i\mapsto\lambda(L_i) Q(f_i)$, where $\lambda\in V^*$ and $Q$ is a
polynomial in coordinates on $U$ of degree at most $a$. Put $E_{-1}=0$.
The leading coefficient functional takes value one on every locator.
Polynomial functions separate the distinct messages, so products of
affine linear separators eventually give all indicator functions.

For $c\in E_{a-1}^\perp$, form
$$
 \sum_i c_i L_i(T)\prod_{j=1}^a f_i(X_j).
$$
On setting $X_j=T$, replace $L_i(T)f_i(T)$ by $H(L_i)(T)$. Each
coefficient is then zero by linearity of $H$ and the defining
annihilation. The tensor therefore belongs to $W_a$. Its kernel
as a map from $E_{a-1}^\perp$ is $E_a^\perp$, since contraction
against coordinate functionals gives every monomial of degree $a$
times a locator functional. This bounds the dimension increment by
$\dim W_a$ without any division by factorials.

For $a\ge s+1$, regard the $X_j$ as algebraically independent over
$F$. The resulting polynomial in $T$ belongs to the scalar extension
of $V$ and vanishes at all $X_j$. Evaluation at $s+1$ independent
indeterminates is injective on that space. Indeed, for a basis with
distinct leading degrees, the evaluation determinant has a unique
lexicographically largest monomial. Hence $W_a=0$ there. Summing
the increments proves (1).

## Contraction with a cap on the kernel

For arbitrary polynomial spaces of dimensions $r\ge1,s+1\ge1$,
$W_1$ is the kernel of multiplication. Write $q_0=\dim W_1$.
Taking increasing leading degrees in both bases, first varying the
first index and then the second, gives $P\ge r+s$. Consequently
$q_0=r(s+1)-P\le(r-1)s$.

We bound $\sum_{a\ge0}\dim W_a$ by $F(r,s,q)$ for any
$q_0\le q\le(r-1)s$. Set $F(r,s,0)=s+1$. For $q>0$ put
$$
 F(r,s,q)=\max_{\lceil q/(r-1)\rceil\le c\le\min(q,s)}
 \left(F(r-1,s,q-c)+
 F\left(r,c-1,\min\{q-\lceil q/s\rceil,(r-1)(c-1)\}\right)\right).      \tag{2}
$$
At the largest cap the only choice is $c=s$, both child caps are
maximal, and Pascal's identity gives $F(r,s,(r-1)s)=\binom{r+s}{r}$.

To prove the bound, extend scalars by an independent indeterminate
$\xi$. This preserves the ranks of all original linear maps. Write
$U_\xi,V_\xi$ for the spaces killed by evaluation there. Let $c_0,b_0$
be the ranks on $W_1$ of evaluation in its first and last variable
respectively. The first image lies in $V_\xi$, so $c_0\le s$.
Evaluation at $r-1$ independent first-variable points has zero joint
kernel on $W_1$. Indeed the surviving first factor has dimension one
and multiplication on its tensor product with $V$ is injective.
Exchanging factors gives the second of the bounds
$$
 q_0\le(r-1)c_0,\qquad q_0\le s b_0.
$$

Choose $c=\max(c_0,\lceil q/(r-1)\rceil)$ and enlarge the first
image to a $c$-dimensional subspace $V'\subseteq V_\xi$. This is
an admissible choice in (2). For $a\ge1$, evaluation in the first
variable of $W_a$ has kernel $W_a(U_\xi,V)$ by symmetry. Its image
lies in $W_{a-1}(U,V')$ since each coefficient in the other message
variables starts in $W_1$ before evaluation, and the other diagonals
still vanish. Summing these inequalities includes $W_0$ once in
the first child.

The first child's multiplication kernel has dimension $q_0-c_0\le q-c$.
For $c>c_0$ this follows from monotonicity of
$t-\lceil t/(r-1)\rceil$. The second child's kernel lies in the
kernel of last-variable evaluation on $W_1$, hence has dimension
at most $q_0-b_0\le q-\lceil q/s\rceil$. It also has the elementary
cap $(r-1)(c-1)$. This proves (2) by induction on $r+s$. At $q=0$
all positive-order tensors vanish by taking coefficients in all but
one message variable.

The recurrence is nondecreasing in both $s$ and $q$ for fixed $r$
on the admissible domain. For an increase in $s$, retain each old
choice of $c$. For a unit increase in $q$, increase $c$ by one only
if the new lower endpoint requires it. In each case both children's
dimension and kernel caps can only increase. This proves monotonicity
by induction on the larger dimension sum, using $F(r,s,q)\ge s+1$
at the transition from zero.

## Why minimum growth is impossible

Suppose $P=r+s$ at a split in the table below. Impose $r-2$ successive
independent generic point conditions on $U$, extending scalars as above.
Each condition lowers the dimension of the product by at least one,
since the old product has a member nonzero there. The elementary lower
bound forces equality throughout. For the two remaining basis elements
$u_0,u_1$ put $R=u_1/u_0$. Then $R$ is nonconstant and
$\dim(V+RV)=\dim V+1$.

Set $V_j=\{v\in V:R^i v\in V\text{ for }0\le i\le j\}$.
We have $\dim V_1=s$, and multiplication by $R$ induces injections
$V_j/V_{j+1}\to V_{j-1}/V_j$ for $j\ge1$. Each drop is at most one,
so choose $0\ne L\in V_s$. The polynomials $L,LR,\ldots,LR^s$
are independent since $R$ is transcendental over the extended scalar
field. They form a basis of $V$.

Write $R=a/b$ in lowest terms and $h=\max(\deg a,\deg b)$.
Since $b^s$ divides $L$ and $LR^s$ has degree at most $e$, we have
$sh\le e$. Thus $h\le\lfloor e/60\rfloor=8738131<g$.
For adjacent basis elements $L_j=LR^j$, the polynomial
$bH(L_{j+1})-aH(L_j)$ vanishes on the grid by the definition of $H$.
Its degree is at most $D+e+h<n$, so it is identically zero. Therefore
$H$ acts on this basis, and hence on all of $V$, by one common rational
multiplier. On the actual locators this forces all messages equal.
This contradiction proves $P\ge133$.

## Numerical upper bounds

For each split the table gives the least cap $q$ where (2) exceeds
$B$ and the corresponding upper bound $r(s+1)-q$ on $P$ for overflow.
The entries are necessary conditions only.

| $r$ | $s$ | Minimum kernel dimension | Maximum product rank |
|---:|---:|---:|---:|
|60|72|4247|133|
|61|71|4253|139|
|62|70|4209|193|
|63|69|4208|202|
|64|68|4213|203|
|65|67|4217|203|
|66|66|4219|203|
|67|65|4219|203|
|68|64|4218|202|
|69|63|4215|201|
|70|62|4216|194|
|71|61|4263|139|
|72|60|4259|133|

For example, $P\ge204$ at $r=s=66$ gives
$M\le F(66,66,4218)=152033800230877348016210866366379885346<B$.
The [integer verifier](../../../scripts/probes/probe_locator_product_rank.py)
checks the overlap interval, the height comparison and both sides of
every tabulated kernel cutoff.

    python3 -B scripts/probes/probe_locator_product_rank.py
