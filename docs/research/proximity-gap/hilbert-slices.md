# Fast counts for the order-three Taylor blocks

The [Taylor–Hilbert calculation](taylor-hilbert-lists.md) replaces a
rank computation by counting low-weight monomials that survive on a
band of lattice points. At interpolation multiplicities around $10^5$,
even enumerating all the blocks is expensive. Here three disjoint sets
of omitted monomials have counts that can be summed over **intervals of
blocks** by prefix sums. The resulting rank bound for a full support takes
$O(m+W+v\log(m+W+2))$ integer operations.

The [uncapped](../../../scripts/probes/fourth_order_lists/hilbert_slices.py)
and [capped](../../../scripts/probes/fourth_order_lists/capped_hilbert_slices.py)
scripts use this written argument and check the counts by enumeration
on small inputs. Neither the optimality of the counts nor that of a
chosen split is required.

## The support and the block bound

Use the [order-three support](repeated-derivative-lists.md) with
total jet degree $t\le v$, derivative weight $w\le W$, and
$0\le x<L-(k-1)t$ for the power of $X$. Optionally impose the additional
cap $c$ on the power of $Y_3$. Translation in $X,Y_0$ preserves these
bounds. Assume characteristic zero or greater than $2W+v+1$.

Write $C(t,a)$ for the number of nonnegative triples $(i,j,r)$ with
$i+j+r\le t$ and $i+2j+3r<a$. A negative degree bound gives zero.
The variant with $r\le c$ is
$$
 C_c(t,a)=C(t,a)-C(t-c-1,a-3(c+1)).
$$
Without a cap use $C$ throughout. Put $A_t=C_c(t,W+1)$.
Index blocks by $y=w-x$ and set
$$
 M=m+y-t,\qquad T=W-m+t+1,\qquad z=T-y=W-M+1 .
$$
Only $t-m<y\le W$ contribute. A column count gives rank at most
$A_t-C_c(t,y)$. For $M\le W+1$ a row count in the successive
Taylor remainders gives $C_c(t,M)$. In the uncapped script, layers
with no simultaneous $1\le y,M\le W$ can use the
[ordinary row and column bounds](third-order-list-bounds.md) directly.

For $1\le y,M\le W$, equations (1) and (2) of the
[Taylor–Hilbert calculation](taylor-hilbert-lists.md#cutting-down-the-monomials)
allow us to subtract from $C_c(t,M)$ any lower bound on the number
of triples counted by $C_c(t,y)$ that violate at least one of
$$
 r<z,\qquad 3i+2j+r\le 3t-M,\qquad j+2r<z+c.               \tag{1}
$$
We use the last inequality only with a cap. Replacing $\min(c,t,\lfloor
W/3\rfloor)$ there by $c$ only weakens it. Count violations in order,
omitting an earlier violation from every later count.

## Three disjoint savings

**First.** Count $r\ge z$ by subtracting $z$ from $r$. This saves
$C(t-z,y-3z)$ without a cap. With a cap it saves zero for $z>c$,
and otherwise
$$
 C(t-z,y-3z)-C(t-c-1,y-3(c+1)).
$$
For the remaining two counts let $q=\min(z-1,c)$, or $q=z-1$
without a cap. Write $G(a)$ and $H(a)$ for the numbers of nonnegative
triples of weight strictly below $a$, with weights $(3,4,8)$ and
$(1,1,2)$ respectively. Nonpositive arguments give zero.

**Second.** We want $r\le q$ and $3i+2j+r>3t-M$. Replace $i$ by
$\ell=y-i-2j-3r-1$. The remaining conditions on $(\ell,j,r)$ are
$$
 \ell,j,r\ge0,\quad 3\ell+4j+8r<m+4(y-t)-3,\quad
 \ell+2j+3r<y,\quad \ell+j+2r\ge y-t-1.
$$
Use the smaller cutoff $U=\min(m+4(y-t)-3,2y)$ in the first
weighted inequality. This implies the next one by doubling it. Put
$b=y-t-1$. Subtract every violation of the last inequality with
$r\le q$, even if it fails the first. We obtain the lower bound
$$
          G(U)-G(U-8(q+1))-H(b)+H(b-2(q+1)).
$$
A negative lower bound is harmless.

**Third, with a cap.** Put $d=z+c$. Use this saving only if
$$
          y\le t+c+2,\qquad 8y\le 4t+4T+4c+3-m.              \tag{2}
$$
For $r\le q$ and $j+2r\ge d$, the weight bound implies
$$
 i+j+r\le y-1-d+q\le t,\qquad
 3i+2j+r\le3y-3-4d\le3t-M.
$$
Here $d-q\ge c+1$ and the last inequality follows from (2).
These triples are disjoint from both previous sets. Substitute
$j'=j+2r-d$ and $r'=q-r$. Since $d>2q$, nonnegative $j',r'$
with $r'\le q$ recover nonnegative $j,r$. The only remaining
condition is $i+2j'+r'<y-2d+q$. This saves
$$
                  H(y-2d+q)-H(y-2d-1).
$$

## Summing the bounds

At each $t$, use the improved row bound below a split $s$ and
the column bound from $s$ onwards. For a nonempty layer the capped
script chooses $t-m+1\le s\le\min(T,W+1)$, so every row block
has $M\le W$. For $y\le0$ use the unmodified row count.
Binary search is only a way to choose a split. The bound holds
whether or not the comparison changes sign just once.

For each count, the required cutoffs are affine functions of $y$
on a bounded number of intervals. For $C(t-z,y-3z)$ first restrict
to $t\ge z$. The [eight-term formula](repeated-derivative-lists.md#4-reproducing-the-large-integer-counts)
expresses $C(t',a)$ in terms of the unrestricted count $F$ with weights
$(1,2,3)$ at arguments
$$
                  a-|I|t'-\sum_{i\in I}i,\qquad I\subseteq\{1,2,3\},
$$
with signs $(-1)^{|I|}$. Thus the slopes for $t'=t-z$, $a=y-3z$
are $4,3,2,1$. For any fixed positive slope $e$, tabulate
$\sum_{j\ge0}F(a-ej)$, stopping at nonpositive arguments. A difference
of two entries sums a progression over any interval. The same rule
applies to $G,H$, with slopes at most twelve after splitting at
the changes in $q,U$ and at (2). All table lengths are $O(m+W+1)$.

Both scripts return $\sum A_t,\sum t A_t$ and the total per-site
rank bound $R$. When all widths are positive, the number of source
monomials is $L\sum A_t-(k-1)\sum t A_t$. If this exceeds $nR$,
the simultaneous kernel contains a nonzero equation. The cap can
then be forgotten in applying the [repeated partial derivative
argument](repeated-derivative-lists.md#1-capturing-the-partials).
This count says nothing about the list size without a separate
bound on solutions of the equation.

## An additional inequality on the derivative exponents

The [third script](../../../scripts/probes/fourth_order_lists/tilted_hilbert_slices.py)
removes some derivative monomials at the top of the weight range.
At fixed weight $w=i+2j+3r$, a triple of small sum $i+j+r$ is
already present at low jet degrees $t$. Those layers can cost more
in rank than they contribute to the source surplus. A single linear
inequality can remove many of these triples while retaining others at
the same weight. Require
$$
                 2i+5j+8r\le B,
       \qquad\text{equivalently}\qquad i+j+r\ge 3w-B.       \tag{3}
$$
Here $i,j,r$ are the exponents of $Y_1,Y_2,Y_3$. We retain the caps
$w\le W$, $r\le c$. Translating $X,Y_0$ preserves (3).
Both directions of the change between the $U$ and $V$ bases in the
[Taylor calculation](taylor-hilbert-lists.md#converting-the-matrix)
replace a variable only by variables of the same or smaller index.
The new variable costs $0,2,5,8$ are nondecreasing, so the restricted
spans in the two bases still coincide.

Set
$$
 b=\min(W+1,\lfloor(B+t)/3\rfloor+1),\qquad
 d_w=3w-B-1.
$$
A triple in degree $t$ has $w<b$. For $w<b$ the omitted triples at
exact weight $w$ have sum at most $d_w<t$, independent of $t$. Thus
for $a\le b$ the new count below $a$ is
$$
 C'(t,a)=C_c(t,a)-D(a),\qquad
 D(a)=\sum_{0\le w<a}\big(C_c(d_w,w+1)-C_c(d_w,w)\big).
$$
The new source count is $A_t=C'(t,b)$. Compute $D$ and its prefix
sums just once for all $t$.

In this layer replace $W$ everywhere in the block argument by $b-1$,
in particular $T=b-m+t$. For $1\le y,M\le b-1$ let $f,g$ denote
the projections onto the low $U,V$ coefficients at cutoffs $y,M$
respectively. The rank is
$$
        C'(t,M)-C'(t,y)+\dim f(\ker g).
$$
To bound the last term enlarge the space by dropping (3) while retaining
the caps $b-1,c$. The original kernel of $g$ is contained in the new
one. The low $U$ coordinates added in this enlargement are zero on
the original space, so the dimension of the projected kernel cannot
decrease. If $e_y$ is the sum of the three savings above computed on
the enlarged space, the last term is therefore at most
$C_c(t,y)-e_y$. We have a row bound
$$
                     C'(t,M)+D(y)-e_y.                       \tag{4}
$$
The correction $D(y)$ allows us to use the earlier monomial reductions
without any further hypothesis on which terms they introduce.

As before use row bounds below a split $s\le\min(b,T)$ and columns
$A_t-C'(t,y)$ thereafter. If $t\ge m+b-1$ the layer has no blocks.
Otherwise only the positive $y$ below $s$ need the correction in (4).
Writing $a_0=\max(1,t-m+1)$, the terms $D(y)$ in both intervals sum
to $\sum_{a_0\le y<b}D(y)$. The script uses this cancellation. It
checks both the counts and the upper bounds by directly expanding
$Y_0=TY_1-T^2Y_2+T^3Y_3+T^4Z$ at the origin and performing elimination
over $\mathbf F_{65537}$ on 1,019 small blocks. In this last substitution
$T$ denotes the local indeterminate.

The presence of (3) alone need not reduce the affine degree bound on
the resulting equation. If $v\ge W$ and $B\ge 2W$, the monomial
$Y_0^{v-W}Y_1^W$ satisfies (3) and simultaneously attains both the
total degree and derivative weight bounds.
