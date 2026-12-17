# Why multiaffine jets cannot even certify a two-word ball

A possible way to keep high-order differential interpolation cheap is
to use arbitrary products of **distinct** jet coordinates. This gives
exponentially many coefficients as the order grows, with each variable
linear when the others are fixed. The following obstruction rules out
this entire space for the usual contact guarantee, even if the
multiplicities are chosen after seeing the received word. Restricting
the frequency support of the coefficient polynomials cannot help.

## Statement

Let $F$ be any field, $0\le r\le D<n$, and take $n$ distinct evaluation
sites with received values $y_a$. Suppose two distinct polynomials of
degree at most $D$ each miss at most $e$ sites, $0\le e\le n$. Fix any
nonnegative integers $m_a$ and define
$$
 M=\sum_a m_a,\qquad T_e=\text{sum of the largest }e\text{ entries},
 \quad L=M-T_e,\quad t_j=\#\{a:m_a\ge j\}.
$$
Let $Q(X,Y_0,\ldots,Y_r)$ have degree at most one in each $Y_i$ and
weighted degree strictly below $L$ for weights $1,D,D-1,\ldots,D-r$.
At each site require order at least $m_a$ in $T$ after the
[forward substitution](contact-division.md)
$$
 X=a+T,\quad Y_0=y_a+TU_0,\quad Y_i=U_{i-1}+TU_i\quad(1\le i\le r)
$$
with the $U_i$ independent. **Then $Q=0$.**

This is an obstruction to a sufficient interpolation test. It neither
establishes a lower bound on the actual list size beyond two nor
rules out larger jet-degree spaces.

## A degree lower bound

Write $Y_S=\prod_{i\in S}Y_i$ for $S\subseteq\{1,\ldots,r\}$ and write
$$
                Q=\sum_S (A_S(X)+Y_0 B_S(X))Y_S.
$$
If every $B_S$ vanishes then every $A_S$ is divisible by
$\prod_a(X-a)^{m_a}$, so $Q=0$ under the cutoff.
Otherwise choose a nonzero $B_S$ with smallest possible $s=\min S$,
using $r+1$ for the empty set. The backward chart
$$
 Y_0=y_a+\sum_{i=1}^r(-1)^{i-1}T^iY_i+(-1)^r T^{r+1} Z
$$
is equivalent by triangular inversion on the free variables. For
$s\le r$ the coefficient of $Y_sY_S$, with its squared slot, can
only come from $T^sB_S$ up to sign. For the empty set use the
coefficient of $Z$. Thus $\operatorname{ord}_a B_S\ge(m_a-s)_+$.

Descend from $j=s-1$ to $1$. The coefficient of $Y_{S\cup\{j\}}$
gives
$$
      A_{S\cup\{j\}}(a+T)\equiv(-1)^jT^j B_S(a+T)
                                   \pmod{T^{m_a}} .            \tag{1}
$$
All other potential $B$ terms have smaller minimum index. Before
step $j$ we have order at least $(m_a-j-1)_+$ for $B_S$.
If the displayed $A$ is nonzero, it therefore has degree at least
$M-t_{j+1}$, since it pays the full order when $m_a\le j$ and
loses at most one otherwise. Its monomial costs at least $D-j$
more. If it is zero, (1) improves the order of $B_S$ to
$(m_a-j)_+$. If we reach the end, $B_S$ itself has degree at
least $M-t_1$ and its monomial costs at least $D$. Consequently
a nonzero $Q$ under our strict cutoff requires some $0\le j<s$
with
$$
                        t_{j+1}>T_e+D-j.                     \tag{2}
$$
This conclusion holds for every choice attaining the smallest
minimum index.

## Arbitrary multiplicities

The difference of the two messages has at most $D$ roots, so
$2e\ge n-D$ and $e\ge1$. If $t_1\le e$, the cutoff is zero.
Suppose first that $t_2\le e<t_1$. The largest $e$ entries absorb
every order above one, so $L=t_1-e$. On the active sites retain
only the simple conditions
$A_S(a)+y_a B_S(a)=0$. For either message $f$, the polynomial
$A_S+fB_S$ has degree below $L$ and at least $t_1-e=L$ roots.
Subtracting its two vanishing identities gives $B_S=0$, and then
$A_S=0$. This step avoids trying to propagate extra orders through
coefficients involving the received values.

Now $t_2>e$, so $T_e\ge2e\ge n-D$ and (2) excludes $j=0$.
For $j\ge1$ satisfying (2), $t_{j+1}>T_e\ge e$, hence
$T_e\ge(j+1)e$. Therefore
$$
 n\ge t_{j+1}> T_e+D-j
 \ge n-1+(2e+D-n)+(j-1)(e-1).
$$
All quantities are integral. Equality throughout the weak bounds is
necessary. In particular
$$
 2e=n-D,\qquad t_{j+1}=n,\qquad T_e=(j+1)e,\qquad
                 (j-1)(e-1)=0 .
$$
All the orders must be the same $m=j+1\ge2$. We must have
$r\ge m-1$. This is the only case left by the degree argument.

## The equality case

Treat the slots $Y_i$ for $i\ge m$ as independent elements of an
extension field. This preserves nonzeroness, can only decrease the
weighted degree, and leaves the backward contact test through
order $m-1$ unchanged. We can thus work with $r=m-1$.

For any nonzero $B_S$ of minimum index $s$, (2) still applies. With
uniform $m$ and the equalities just obtained, $t_{j+1}=n$ for
$0\le j\le m-1$, and $T_e+D-(m-1)=n-1$. Thus (2) is possible
only at $j=m-1$. This requires $s=m$, so **only $B_\varnothing$
can be nonzero**. Coefficients $A_S$ with $|S|\ge2$ now have the
full order everywhere and vanish. Write $B=B_\varnothing$.
Equation (1) at $j=m-1$ gives
$$
 A_{\{m-1\}}(a+T)\equiv(-1)^{m-1}T^{m-1} B(a+T)\pmod{T^m}.
$$
This coefficient must be nonzero, since otherwise the descent would
continue and (2) would have to hold at a smaller index. Its degree is
at most $L-1-D+(m-1)=(m-1)n$. Hence it is a nonzero scalar multiple
of $\prod_a(X-a)^{m-1}$ and $B(a)\ne0$ for every site.

Finally the specialized equation is affine linear in the jet slots.
Substitution of either message and its Hasse derivatives gives the
zero polynomial by the strict cutoff and the contact on its hits.
At each evaluation site every positive-slot coefficient vanishes
there by (1). Subtracting the two identities at that site gives
$B(a)(f(a)-g(a))=0$. Thus the messages agree everywhere, a
contradiction. No factorial or characteristic restriction was used.

## Direct checks

The [matrix verifier](../../../scripts/probes/fourth_order_lists/multiaffine_contact.py)
expands the forward chart and computes rank by finite-field elimination.
It tests all 729 assignments of orders in $\{0,1,2\}$ on a six-site
irregular grid with two messages, all 625 centres on four sites over
$\mathbb F_5$ at the centre-independent degree bound, and distance-two
instances through order $D+1$. On eight sites over the BLS scalar
field, at $D=r=2$ and five required agreements the example has rank
28 on 28 columns. Allowing $Y_0^2$ gives rank 28 on 30 columns.
This last test illustrates the limit of the obstruction.
