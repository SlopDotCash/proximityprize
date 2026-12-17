# The largest cubic path class at order 128

For the [negative-doubling construction](new-quotient.md) on
$N=128$ quotient sites, prescribe a path count separately at each
odd leaf and prescribe the expansion phase. Among all such choices,
the largest class of size-36 supports has exactly **1,257,484,486**
members. Only the constant path vector two attains this maximum.
Its maximizing phases are exactly $2\pmod4$.

Thus allowing unequal targets on different paths cannot push a
single class past the second named prime's budget of $2^{31}$.
At quarter rate and length $2^{30}$ the construction gives this
many words within **763,363,329 errors** of a single centre in
either named field. The class exceeds the first budget by
183,742,662 and falls short of the second by 889,999,162.

In characteristic zero the same maximum holds for *all* messages
around the specified family of centres at that radius. The last
section explains what remains open over finite fields. These
results use written proofs and exact arithmetic outside Lean.

## Counting size and phase together

The tree consists of the nonzero residues modulo 128. Each node
except the root 64 has parent $-2j$ modulo 128. The odd leaves have
height one and the root has height seven. For a selected subset $T$
write $v_T(i)$ for the number of selected nodes on the path to leaf
$i$, including both ends. For leaves put $w(j)=0$. For an internal
node with children $b,b+64$ put
$$
 w(j)=j+w(b)+w(b+64)\pmod{128}.
$$
The expansion phase is $S_T=\sum_{j\in T}w(j)$ modulo 128.

For prescribed leaf targets $V$ on a subtree of height $r$ and
$i$ selected ancestors above the subtree, let $F_{V,i}$ enumerate
the feasible selections by size and phase in variables $X,Z$ with
$Z^{128}=1$. The size counts just the selected nodes in that
subtree. There are $8-r$ rows, $0\le i\le7-r$. At a leaf the row
is $X^{V-i}$ if $V-i\in\{0,1\}$ and zero otherwise. Splitting
the targets as $(L,R)$ under node $j$ gives
$$
 F_{(L,R),i}=F_{L,i}F_{R,i}+XZ^{w(j)}F_{L,i+1}F_{R,i+1}.
$$

It suffices to store the table at standard root $2^{r-1}$.
Multiplication by an odd residue carries the tree to itself,
commutes with the parent map and multiplies all phase weights by
that residue. Each actual child is an odd multiple of the standard
root at height $r-1$. Use that multiplier to permute the phases
and transport the leaf order before combining. The two child
targets are ordered, so both orders enter the search.

## A Fourier bound for pruning

Set $z=2/3$. Evaluate at $X=z e^{i\theta}$ and $Z$ a complex
128th root of unity, using the uniform product measure. On vectors
of rows at a fixed frequency define
$$
 (\mathcal B F)_i=|F_i|^2+z|F_{i+1}|^2.
$$
For $r\le6$ set
$$
 U_r(V)=z^{-36}\mathbb E[(\mathcal B^{7-r}F_V)_0].
$$
For a complete tree also put $U_7(V)=z^{-36}\mathbb E|F_{V,0}|$.
Every size-$s$, phase-$S$ count is bounded by $z^{36-s}U_7(V)$
by Fourier coefficient extraction. Crucially,
$$
 U_{r+1}(L,R)\le\sqrt{U_r(L)U_r(R)}.
$$
Indeed, at each frequency apply Cauchy–Schwarz to the two root
choices to obtain
$|F_{(L,R),i}|\le\sqrt{(\mathcal B F_L)_i(\mathcal B F_R)_i}$.
If $|P_i|\le\sqrt{Q_i R_i}$ with nonnegative $Q_i,R_i$, the same
inequality gives $(\mathcal BP)_i\le
\sqrt{(\mathcal BQ)_i(\mathcal BR)_i}$. Iterate and apply
Cauchy–Schwarz to the final frequency average. Each child phase
permutation separately preserves that average.

The [verifier](../../../scripts/probes/fourth_order_lists/cubic_path_maximum.py)
computes ceilings of these bounds using integers. For a subtree
with $M=2^r-1$ nodes multiply a size-$s$ coefficient by
$2^s3^{M-s}$. This scales the evaluation by $3^M$.
Take each row's autocorrelation, subtracting sizes in the integers
and phases modulo 128. Combine consecutive rows with multipliers
three and two, so the new scale is $3^{2M+1}$. At the final step
the average keeps only the constant coefficient, a sum of squares.
The normalizing divisor including $z^{-36}$ is $2^{36}3^{91}$.

## Exhausting the targets

First impose equal targets within each bottom sibling pair. There
are four such pairs at height four, each with target in $0,\ldots,7$.
A target survives this first step if any ancestor row is nonempty.
At subsequent heights process a pair only when the product of
its two ceiling bounds exceeds the square of the new cutoff.
Keep it if its computed ceiling exceeds the cutoff. At height seven
use the exact largest size-36 phase coefficient in place of the
ceiling.

| Height | Tables examined | Retained | Cutoff | Maximum |
|---:|---:|---:|---:|---:|
| 4 | 4096 | 656 | 0 | 8,771,988,598 |
| 5 | 252 | 9 | 400,000,000 | 2,627,864,507 |
| 6 | 24 | 2 | 1,060,000,000 | 1,466,325,210 |
| 7 | 3 | 1 | 1,257,484,485 | 1,257,484,486 |

Every discarded table stays harmless. The maximum at each height
exceeds the cutoff, and the verifier checks
$$
 400000000\cdot2627864507 < 1060000000^2,\qquad
 1060000000\cdot1466325210 < 1257484485^2 .
$$
Thus even pairing a discarded table with the largest available
bound cannot pass the next cutoff. At height six the two survivors
are constant two and constant three, with bounds 1,466,325,210 and
1,123,433,054. At height seven only constant two remains. Its size-36
population over all phases is 80,470,714,473. The verifier compares
its entire distribution with the earlier
[constant-target recursion](../../../scripts/probes/sponsor_ceilings/named_cubic.py)
and checks the maximizing phases.

Now suppose $b>0$ sibling pairs have unequal leaf targets. In any
feasible selection the difference must be one, and exactly the leaf
with the larger target is selected. Remove these $b$ forced leaves
and decrease their targets by one. This injects the original class
into the class at size $36-b$ with equal bottom siblings and unchanged
phase. The height-six maximum bounds $U_7$ for *every* such resulting
vector, including those discarded at height seven. Its coefficient
is therefore at most
$$
 (2/3)^b\cdot1466325210\le977550140 .
$$
This completes the search over arbitrary path vectors.

Run `python3 -B scripts/probes/fourth_order_lists/cubic_path_maximum.py`
from the repository root. The two direct controls enumerate all
$2^{15}$ subsets at each of roots 8 and 56. They compute path counts
by following parents and phases by counting how many selected
ancestors expand each internal node. Each gives 311 nonempty
equal-sibling tables at ancestor count zero. They check every row
of all 4096 transported tables, including the empty rows.

## Rigidity for the rational centres in characteristic zero

Normalize the evaluation coset to $\mu_n$ by scaling the variable.
Take $n=2^{30}=128h$, $h=2^{23}$ and $k=32h$. Work over a field
containing a primitive $n$th root. Fix a monic locator $R$ on
36 distinct points of $\mu_{128}\setminus\{1\}$ and $a\in\mu_h$.
Write
$$
 B(Y)=Y(Y^2+Y+1),\qquad D(Y)=(Y-1)B(Y),\qquad
 H(X)=\frac{X^h-1}{X-a}.
$$
Take the received value $H(x)R(x^h)/D(x^h)$ if $x^h\ne1$, and
zero on the pole fibre $x^h=1$. For each size-36 locator $L_T$
with the same remainder as $R$ modulo $D$, the
[locator construction](new-quotient.md#one-received-word) gives
$$
 P_T(X)=H(X)\left(\frac{R-L_T}{D}\right)(X^h).
$$
The quotient has degree at most 31 by monicity. The messages are
distinct, have degree below $32h$ and agree on at least
$36h+h-1=310378495$ sites. By the forward expansion identity,
matching path vectors and phase suffice for this construction in
either named prime field as well as in characteristic zero.

Conversely take any polynomial $P$ of degree below $32h$ meeting
this agreement threshold. Away from the pole fibre its agreements
are precisely the roots on the grid of
$$
 W(X)=R(X^h)-(X-a)B(X^h)P(X).
$$
This is monic of degree $36h$. The subtracted term has degree at
most $35h$, so the first $h-1$ coefficients below the leading one
are zero. At least $36h-1$ distinct roots are known away from the
pole fibre. The remaining root, counting multiplicities, is in
$\mu_n$ too, since the product of all the roots is
$W(0)=R(0)\in\mu_{128}$. Newton's identities give
$$
                     \sum_{W(\alpha)=0}\alpha^j=0
                     \qquad(1\le j<h)
$$
with multiplicities.

Now assume characteristic zero. For a primitive $n$th root $\xi$
let $c_i$ be the root multiplicity at $\xi^i$. The equation for
$j=1$ and the minimal polynomial $X^{n/2}+1$ over the rationals
give $c_i=c_{i+n/2}$ by reducing the sum modulo that polynomial.
Inductively, after grouping into blocks of size $2^b$ with equal
multiplicities at indices congruent modulo $n/2^b$, use the
equation at $j=2^b$. Divide by $2^b$ and apply the same argument
to the primitive root $\xi^{2^b}$. The last step uses $j=h/2$.
Thus the multiplicities are constant on each fibre of $X^h$.

A repeated fibre would waste at least $h>1$ roots, contradicting
the number of distinct ordinary roots. Since $W(a)=R(1)\ne0$,
the pole fibre is absent. Therefore $W(X)=L_T(X^h)$ for a size-36
support $T$ disjoint from the pole. The identity
$$
 R(X^h)-L_T(X^h)=(X-a)B(X^h)P(X)
$$
gives equality at $Y=1$ by evaluation at $a$. Also $B$ divides
$R-L_T$, since any nonzero remainder of degree below three would
remain nonzero of degree below $3h$ after substitution. As
$B(1)=3\ne0$, we obtain divisibility by $D$ and hence $P=P_T$.

The [characteristic-zero cubic inverse](cubic-inverse.md#statement)
identifies these remainder classes with the path and phase classes.
Consequently the maximum list size over these centres at this
threshold is exactly **1,257,484,486** in characteristic zero.
Repeating the centre across any positive interleaving width gives
the same result. Two rows of an agreeing message coincide on more
than $k-1$ sites and hence are equal.

## A restriction over the named fields

The [finite-field inverse](named-cubic-inverse.md) now rules out
collisions of distinct path and phase classes in both named fields. There is still a necessary condition on any
message outside the fibre construction. Let $A$ be the distinct
roots of $W$ on the grid away from the pole fibre. For $\lambda\in\mu_h$,
$$
 W(\lambda X)-W(X)=B(X^h)
 \big((X-a)P(X)-(\lambda X-a)P(\lambda X)\big).
$$
The factor in parentheses has degree at most $32h$, and $B(X^h)$
does not vanish on the grid. Unless $\lambda$ stabilizes $W$,
we have $|A\cap\lambda A|\le32h$ by counting common roots.
If the stabilizer has order $s$, and $m_y$ counts points of $A$
above $y$, summing the intersections over all shifts counts
$\sum_y m_y^2$ ordered pairs. Therefore
$$
 \sum_y m_y(h-m_y)\ge(h-s)(|A|-32h).
$$
A full stabilizer makes $W$ a polynomial in $X^h$ by coefficient
comparison, so the fibre argument applies directly. Otherwise
$s\le h/2$ and every nonstabilizing shift loses at least $4h-1$
ordinary roots. Messages outside the fibre construction remain possible.
The [inverse proof](named-cubic-inverse.md) strengthens the
stabilizer restriction to $s\le h/4$. The search
also gives no upper bound for arbitrary received words.
