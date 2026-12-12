# A cubic denominator from negative doubling

On any multiplicative coset of length $n=2^{30}$, at dimension
$k=2^{28}$ and every positive interleaving width, some received word has
at least
$$
1\,523\,565\,898\,729\,716\,373\,901\,726\,759\,818\,351\,373\,228\,935
$$
distinct codewords at distance at most **794,820,609**. This exceeds the
list budget $\lfloor q/2^{128}\rfloor$ for every sponsor field of order
$q<2^{256}$. It improves the [quarter-rate failure bound](sponsor-regime-ceilings.md)
by **2,097,152 errors**. The Lean theorem
[`CubicSynthesis.quarter_failure`](../../../ArkLib/Research/ProximityGap/Frontier/CubicSynthesis.lean)
constructs the over-budget list on the given coset. The
[exact integer verifier](../../../scripts/probes/sponsor_ceilings/new_quotient.py)
also checks small examples.

## Why a cubic denominator helps

In the usual construction a quotient root supplies a whole fibre of
agreements. To keep the message degree small while adding more roots,
one wants all the selected monic locators to have the same remainder
modulo a polynomial of high degree. The [two-sign construction](simultaneous-pole-lists.md)
fixes products at $0,1,-1$. Here the additional conditions come from
$Y^3-1$. On that quotient ring, inversion of $Y$ is squaring. Consequently
one factor at exponent $j$ can be exchanged for two factors whose
exponents map to $j$ under **negative** doubling, times a monomial unit.
This works for all three cubic roots in one calculation. The cubic
roots need not all lie in the field or on the evaluation grid.

## The joint remainder

Take $N=2^d$, $d\ge2$, and a primitive $N$th root $\zeta$ in the field.
On the nonzero residues modulo $N$ form a binary tree with root $N/2$
and parent $j\mapsto -2j\bmod N$ except at the root. Indeed each parent
step increases the 2-adic valuation by one. The odd residues are the
leaves, and every even node $j$ has the two children $b,b+N/2$ solving
$-2b=j\bmod N$.

Select a set $T$ of $t$ nodes, with exactly $u$ selected nodes on every
root-to-leaf path, endpoints included. Write
$$
 L_T(Y)=\prod_{j\in T}(Y-\zeta^j).
$$
For each even node $j$, in the quotient by $Y^3-1$ one has
$$
 (Y-\zeta^j)
 = -Y\zeta^j(Y-\zeta^b)(Y-\zeta^{b+N/2}).
$$
The right hand side expands to $-Y\zeta^j(Y^2-\zeta^{-j})$.
Replace factors recursively until only leaf factors and monomial
units remain. Each leaf factor occurs $u$ times, once for each
selected ancestor including the leaf itself. Each replacement adds
one factor to the count, so there are $D=uN/2-t$ replacements.
Let $S$ be the sum of their parent exponents, with repetitions, modulo $N$.
The odd roots are exactly the roots of $Y^{N/2}+1$, whence
$$
 L_T(Y)\equiv (-Y)^D\zeta^S (Y^{N/2}+1)^u\pmod{Y^3-1}.
$$

The same $S$ also fixes the constant coefficient. A replacement changes
the sum of exponents by $N/2-2j$ modulo $N$. The final sum is
$u(N/2)^2\equiv0\bmod N$. Thus the original sum is $2S-DN/2$ modulo
$N$, and
$$
 L_T(0)=(-1)^{t+D}\zeta^{2S}=\zeta^{2S},
$$
since $t+D=uN/2$ is even. Therefore, at fixed $t,u$, there are at most
$N$ labels needed to determine $L_T$ modulo $Y(Y^3-1)$. The factors
$Y$ and $Y^3-1$ are coprime. This argument uses polynomial congruences
and remains valid in characteristic three.

## Exact population

Let $C(d,u,t)$ count choices on an ordered complete binary tree of $d$
levels. For the empty tree the only nonzero value is $C(0,0,0)=1$.
Infeasible indices contribute zero. Conditioning on the root indicator
$\epsilon$ and the number $i$ chosen in the left subtree gives
$$
 C(d,u,t)=
 \sum_{\epsilon=0}^1\sum_{i=0}^{t-\epsilon}
 C(d-1,u-\epsilon,i)\,
 C(d-1,u-\epsilon,t-\epsilon-i).
$$
The verifier obtains
$$
 C(9,3,132)=780065740149614783437684101026995903093214576.
$$
Some class of $S$ therefore contains at least $\lceil C(9,3,132)/512\rceil$
sets, the number in the opening statement. This is greater than $2^{140}$.

## Only even phases occur

Every expansion is at an internal node, whose index is even.
It follows that $S$ is even. Thus $N/2$ labels suffice in the
preceding pigeonhole argument. At $N=512$ this strengthens the
list size to **3,047,131,797,459,432,747,803,453,519,636,702,746,457,870**.
The Lean theorem uses the original $512$ labels. On the smaller
quotients this factor of two changes which budgets we can exceed.

## One received word

Normalize the coset to the subgroup by scaling the variable. Set
$N=512$, $h=n/N=2^{21}$ and $m=k/h=128$. Take the class just found,
fix one member $R$, and put $D_0(Y)=Y(Y^3-1)$. The quotient
$$
 Q_T(Y)=\frac{L_R(Y)-L_T(Y)}{D_0(Y)}
$$
is a polynomial of degree at most $132-1-4=127$ by monicity and the
joint remainder. Choose a monic $H(X)$ with exactly $h-1$ distinct
roots in the fibre $X^h=1$ and degree $h-1$. Send the polynomial
$$
 P_T(X)=H(X)Q_T(X^h).
$$
Its degree is below $k$. Distinct sets give distinct locators, hence
distinct polynomials, and evaluation on $n$ sites stays injective.

Set the received value at $x$ to $H(x)L_R(x^h)/D_0(x^h)$ if the
denominator is nonzero, and zero otherwise. Among the $N$th roots
the only zero of $D_0$ is $1$, since $\gcd(3,N)=1$. The fibre over
$1$ contributes at least $h-1$ common agreements. None of the selected
roots is $1$, so each of the $132$ selected fibres gives another $h$
agreements. In total this gives
$$
 132h+h-1=k+5h-1=278\,921\,215
$$
and the claimed distance bound. Repeating the same scalar in each
row gives the identical result at every positive interleaving width.

## Checks and scope

The [population proof](../../../ArkLib/Research/ProximityGap/Frontier/CubicTreeCount.lean)
counts balanced trees. The Lean construction uses products in the
pair of rings $F[Y]/(Y^3-1)$ and $F$ to record the two remainders
together. For $r$ a 512th root of unity, set
$B(r)=(-Y(Y-r),-r)$ and $\phi(r)=(r,r^2)$. At each branch the
[identity](../../../ArkLib/Research/ProximityGap/Frontier/CubicJoint.lean)
$B(r)=\phi(r)B(v)B(-v)$ holds when $rv^2=1$.
Multiplying along the tree shows the selected product is
$\phi(\lambda) B(-1)^3$ for some $\lambda^{512}=1$. This avoids
cancelling factors that could be zero divisors. The remaining
[locator lift](../../../ArkLib/Research/ProximityGap/Frontier/CubicLocatorLift.lean)
and [coset transport](../../../ArkLib/Research/ProximityGap/Frontier/CubicCoset.lean)
give the polynomial witnesses and the bound on joint Hamming errors.
The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

Run **python3 scripts/probes/sponsor_ceilings/new_quotient.py** from the
repository root. In addition to the integer count, the script exhausts
all subsets for $N=16$ over $\mathbb F_{97}$ and $\mathbb F_{257}$, checks
both remainders on all uniform paths, and evaluates a list at all $32$
sites in each field. Only the first field has a nontrivial cube root
of unity. At $N=512$ over the BLS12-381 scalar field it tests every
parent identity and an explicit $132$-set from the recursion. These
tests check the implementation independently of the symbolic argument.
The bound is a first-failure ceiling, and the first failing error
count could be smaller.

## The two named prime fields

The same construction improves five of the [named list bounds](full-prize-review.md).
Here $n=2^{30}$, $p_1=365375409332725729550921208179070755120141565953$
and $p_2=730750818665451459101842416358141509841924915201$.
The budgets are $2^{30}$ and $2^{31}$ respectively.
For each row put $h=n/N$, $t=k/h+4$ and select the indicated uniform
path count $u$. The class size is $\lceil 2C/N\rceil$ using even
phases. Monicity and the same denominator give degree at most $t-5$
for the quotient. The degree after lifting is at most
$h(t-5)+h-1=k-1$. Thus each word has at least $(t+1)h-1$
agreements about the same centre, on every multiplicative coset,
at any positive width.

| Rate | $N$ | $t$ | $u$ | Population $C$ | List size at least | Failure by | Fields |
|---|---:|---:|---:|---:|---:|---:|---|
| $1/2$ | 128 | 68 | 4 | 26,395,060,038,256 | 412,422,813,098 | 494,927,873 | both |
| $1/4$ | 128 | 36 | 2 | 80,470,714,473 | 1,257,354,914 | 763,363,329 | first |
| $1/8$ | 256 | 36 | 2 | 39,959,641,063,745 | 312,184,695,811 | 918,552,577 | both |

For the second prime at quarter rate we can test the actual largest
class, avoiding any slack from the pigeonhole argument. Give leaf
nodes weight zero. Give each internal node weight its index plus the
weights of its two children modulo $N$. This is its contribution to
$S$ when selected, by the definition using full expansion. Track
this sum in the population recursion by convolution. For $N=128$
and $t=36$, the maximum class sizes at $u=0,\ldots,7$ are
$$
 0,\ 174018102,\ 1257484486,\ 861689415,\ 83754016,\ 500,\ 0,\ 0 .
$$
Different uniform targets cannot share a remainder here. At $1$ and
a primitive cube root $\omega$ the ratio of the two locator values
is $(-2)^u$, since $D=64u-36$, $\omega^{64}=\omega$ and
$1+\omega=-\omega^2$. Distinct targets would imply
$(-2)^r=1$ for some $1\le r\le7$, impossible in either named
characteristic. For a fixed target the value at $1$ separates phases.
The maximum lies below $2^{31}$. This rules out the second-prime
claim within the specified uniform-path family.

The [named-field verifier](../../../scripts/probes/sponsor_ceilings/named_cubic.py)
checks the populations and budgets, all $6,435$ size-eight subsets
at $N=16$ for the phase calculation, and sample polynomial lists at
all sites of lengths $256,512$ over both named fields. These five
ceilings use the written proof above. The theorem in Lean concerns
the $N=512$ construction at quarter rate.
