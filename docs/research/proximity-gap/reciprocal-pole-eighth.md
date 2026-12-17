# A reciprocal pole lowers the first-prime eighth-rate list ceiling by one error

For the first named prime
$$
p_1=365375409332725729550921208179070755120141565953,
\qquad B=\lfloor p_1/2^{128}\rfloor=2^{30},
$$
every smooth coset of length $n=2^{30}$, dimension $k=2^{27}$,
and positive interleaving width has a received word with at least
**1,074,805,354 distinct messages within 918,552,551 errors**.
This improves the [previous ceiling](named-cubic-opposite.md) by one error.
The excess over the budget is 1,063,530. This bounds the first failing error count from above. Its exact
value remains open.

The construction below is a written proof with a reproducible exact integer
census. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/ReciprocalPolePalette.lean)
checks the locator derivative and quotient identities, injectivity, the
abstract allocation embeddings, integer Fourier identities, and numerical inequalities. The census
and the production received-word existence statement are **not** kernel-checked.
The two named primes have budgets $n$ and $2n$. The construction here
targets the first. The larger budgets in the BLS-to-256-bit regime and
the MCA question remain separate.

## Supports, remainders and the two labels

Normalize the domain to $\mu_n$, put $h=2^{22}$, and fix a primitive
256th root $\zeta$. Use 36-element supports $T$ of exponents outside
$0,128$, with exactly one selection on every negative-doubling path.
An even exponent $j$ has children $(256-j)/2$ and that exponent plus 128.
Leaves are odd. Define the expansion weight recursively by
$$
 W_j=0\quad(j\text{ odd}),\qquad
 W_j=j+W_l+W_r\pmod {256}\quad(j\text{ even}),
 \qquad S(T)=\sum_{j\in T}W_j\pmod {256}.
$$
We use only $S(T)=0$. Expanding all selected factors to leaves uses
$128-36=92$ expansions. The elementary negative-doubling identity in
[the earlier construction](named-cubic-opposite.md#two-trees-on-the-same-support)
gives, for $L_T(Y)=\prod_{j\in T}(Y-\zeta^j)$,
$$
 L_T(Y)\equiv Y^2(Y^{128}+1)\equiv Y^2+Y\pmod {Y^3-1},
 \qquad L_T(0)=1.
$$
In particular $L_T(1)=2$. Set
$$
 D(Y)=Y(Y^3-1),\qquad
 R(Y)=Y^{36}-2Y^3+Y^2+Y+1,\qquad Q_T=(R-L_T)/D.
$$
The remainder calculation proves divisibility. Monicity cancels the degree-36
terms, so $\deg Q_T\le31$. Also $R'(1)=33$.

Pair each exponent with its negative, using the oriented tree rooted at
$(64,192)$; the first components descend through the children just defined.
For its 127 nodes write $a_i,b_i\in\{0,1\}$, $x_i=a_i+b_i$,
$d_i=a_i-b_i$. Define
$$
 \Delta_i=x_{l(i)}-x_{r(i)},\quad
 C(T)=\sum_{i\text{ internal}}|\Delta_i|,\quad
 \sigma(T)=\sum_i b_i+\sum_{i\text{ internal}}x_{l(i)}\pmod2.
$$
The signed opposite identity shows that $(\Delta,\sigma)$ fixes
$L_T(-1)$ at fixed phase and size. Thus it fixes $Q_T(-1)$.

For the pole use $c_j=(1+\zeta^j)/(1-\zeta^j)$. The logarithmic
derivative and $c_{-j}=-c_j$ give
$$
 L'_T(1)=36+\sum_i d_i c_i,\qquad
 Q_T(1)=\frac{33-L'_T(1)}3=-1-\frac13\sum_i d_i c_i.
$$
Consequently each fixed vector $d$ needs at most one value at the pole.
Different vectors may give equal field values; this causes no problem,
since the supports in different vector classes are disjoint.

## The exact census

The [verifier](../../../scripts/probes/reciprocal_pole_eighth.py) counts two
disjoint collections: opposite classes with $C\le6$, and pole classes
with $C\ge7$.

For the opposite collection start with the existing grouped recurrence on
the state $(u,v,t,r,e,\sigma)$: oriented path sums, support size, root
occupancy, normalized expansion phase $e=S/2\bmod32$, and sign. The
terminal targets are $(u,v,t,e)=(1,1,36,0)$. For a signed difference
label let $w$ be its population over all four compatible full phases.
Select **every** label with $w>16360$, then keep only full phase zero.
There are 155,046 labels before the full-phase restriction and
**1,027,213,354 supports** afterwards. Empty restricted classes may retain
their allocation slots; the count is an upper bound on slots needed.

To recover full phases without grouping by their much larger complete
tables, retain the three integer character sums $(\Re Z,\Im Z,H)$
in addition to the ordinary count. Here $Z=\sum_q n_q i^q$,
$H=\sum_q n_q(-1)^q$, and the full phase is $e+32q\pmod {128}$.
For height $l$, the parent phase is
$$
 (a-b)w_l-e_L+(2^{9-l}-1)e_R\pmod {128},\qquad
 w_l=\begin{cases}2^{l-2}&l\text{ even},\\64&l\text{ odd}.\end{cases}
$$
Both child multipliers are $-1\bmod4$. If the expression using the
residue representatives has quotient $b$ upon division by 32, the
character update is
$$
 Z=i^b\overline{Z_LZ_R},\qquad H=(-1)^bH_LH_R.
$$
The inverse transform is entirely integral:
$$
4(n_0,n_1,n_2,n_3)=
(A+H+2\Re Z,\ A-H+2\Im Z,\ A+H-2\Re Z,\ A-H-2\Im Z).
$$
The program checks nonnegativity, divisibility by four, and conservation
of the ordinary population. Identical coarse tables are grouped by their
cost and entries. Character sums are **summed** across the vectors in a
group; they are not assumed equal for those vectors. Bilinearity of the
update makes the product of these sums exactly the sum over all ordered
pairs of child vectors. The coarse multiplicity remains separate.
The unique decomposition of a support into local bits and two child
supports proves the recurrence by induction.

The complete coarse histogram has 7,308 bins, 53,241,886 labels and
50,019,434,710 supports. Its four full-phase masses are
12,504,151,162; 12,504,776,753; 12,505,730,042; 12,504,776,753.
The implementation separately recomputes and compares **every** coarse
histogram bin with the pre-existing unmarked recurrence.

For the pole collection enumerate all $d\in\{-1,0,1\}^{127}$ with
zero sum along every oriented path, at most twelve nonzero entries, and
$\sum_i d_iW_i=0\bmod256$. A pattern is encoded by disjoint positive
and negative bit masks in preorder. For each pattern, tabulate
$(u,v,t,r,\min(C,7))$, enforcing $a_i-b_i=d_i$. At an internal
node match child path sums, add the parent bits, and add
$|x_l-x_r|$ to the two child costs. Keep $(u,v,t)=(1,1,36)$
and capped cost seven. This also has a unique support decomposition.

Retain patterns with population at least 4,029, sort descending by
$(\text{population},\text{positive mask},\text{negative mask})$,
and take the first 6,273. The 6,369 retained patterns contain enough
entries to make this prescription deterministic. The selected patterns
have the following numbers of nonzero entries:

| Nonzero entries | Selected patterns |
|---:|---:|
| 0 | 1 |
| 8 | 144 |
| 10 | 3,328 |
| 12 | 2,800 |

Their total population is **47,592,000**. Distinct masks give disjoint
supports. The cost restriction separates them from all opposite supports,
without any finite-field collision or characteristic-transfer assumption.

## The production word

Take $g=26$. Choose a monic simple-root polynomial $H$ with
$h-163098=4031206$ roots over $X^h=1$ and $163097$ roots
over $X^h=-1$. Its degree is $h-1$. Let
$P_T(X)=H(X)Q_T(X^h)$, of degree at most $32h-1=k-1$.

Outside the two reserved fibres receive $H(x)R(x^h)/D(x^h)$.
This is defined: the only cube root in $\mu_{256}$ is 1. Receive zero
at every root of $H$. There are 163,098 free pole sites, exactly
$6273g$, and 4,031,207 free opposite sites, at least
$155046g=4031196$. Give each class $g$ disjoint sites in its
own fibre and receive its common value $H(x)Q_T(\pm1)$ there.
Fill the eleven remaining sites arbitrarily.

Every selected message agrees on its 36 full support fibres, the
$h-1$ common zeros, and its 26 assigned sites. These sets are disjoint,
so it has at least $37h-1+26=155189273$ agreements. Distinct supports
give distinct monic locators, hence distinct quotients and lifted
polynomials. Since their degrees are below $k<n$, they give distinct
evaluation words. Thus the single centre has the claimed
$1027213354+47592000=1074805354>B$ messages at
$n-155189273=918552551$ errors.
Rescaling the input handles every coset; repeating the scalar centre and
messages handles every positive interleaving width.

## Validation and remaining scope

Run the following commands from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/reciprocal_pole_eighth.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReciprocalPolePalette.lean
```

The Python run limits address space to 12 GiB, uses exact integers and
finite-field arithmetic, and reads no stored result tables. It checks
130 full-phase recurrence cases against direct support enumeration at
orders 16 and 32, plus 701 independently enumerated pole supports.
It certifies the named primes by the existing Lucas certificates and
checks the required power orders. Ten physical scalar words at length
8,192 over the two actual named fields are checked at every site;
expanded-polynomial evaluations independently check the composition.
These smaller words test the implementation. The production claim follows
from the explicit construction and the production-scale integer census above.

All fourteen public Lean declarations print only `propext`,
`Classical.choice`, and `Quot.sound`. No assertion about the census is
imported into Lean. Full formal verification of that recurrence and its
connection to the production support family remains open. No matching
safety theorem, P2 improvement, MCA improvement, or full prize resolution
is claimed.
