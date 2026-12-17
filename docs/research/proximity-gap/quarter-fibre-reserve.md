# A third reserved fibre improves both named eighth-rate lists

At length $n=2^{30}$, dimension $k=2^{27}$ and tolerance $2^{-128}$,
every smooth coset over the named fields has a received word with these lists,
for every positive interleaving width:

| Field | Errors | Distinct messages | Budget | Excess | Improvement |
|---|---:|---:|---:|---:|---:|
| $p_1$ | **918,552,541** | **1,088,069,446** | 1,073,741,824 | 14,327,622 | **10 errors** |
| $p_2$ | **918,552,566** | **2,259,806,355** | 2,147,483,648 | 112,322,707 | **3 errors** |

Here
$$p_1=365375409332725729550921208179070755120141565953,\qquad
p_2=730750818665451459101842416358141509841924915201.$$
The comparisons are against the [reciprocal-pole P1 ceiling](reciprocal-pole-eighth.md)
and the [opposite-fibre P2 ceiling](named-cubic-opposite.md).
These are upper bounds on the first failing error count, with no matching safety claim.

The [overlap refinement](pole-overlap-refinement.md) lowers both counts by a
further error. This construction uses a written proof and an exact census.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterFibreReserve.lean)
proves the new root-avoidance argument, the common vanisher's exact zero set and
degree, independent allocations, their sharp marginal capacity, the lifted degree
bound, a semantic lift to the actual scalar RS list, and endpoint arithmetic.
The lift takes the finite quotient family and its identities as explicit hypotheses.
The census and the full production RS existence
statement are **not kernel-checked**. There is no new sixteenth-rate, MCA, or
BLS-to-256-bit-regime bound.

## Moving the common zeros

Set $h=2^{22}$ and let $\zeta$ generate $\mu_{256}$. Keep the
[36-site cubic locators and their two labels](reciprocal-pole-eighth.md#supports-remainders-and-the-two-labels).
Their baseline agreement is $36h+(h-1)$: 36 full quotient fibres and the
common roots of a polynomial $H$ of degree $h-1$.

Previously the roots of $H$ occupied the same two fibres used for the labels.
This left only $h+1$ positions in total for the two palettes. Instead reserve
the fibre $X^h=\zeta^{64}$ and put all $h-1$ roots of $H$ there. The serving
fibres $X^h=1$ and $X^h=-1$ now each have all $h$ positions available.

The support restriction is inexpensive for two different reasons. Opposite
classes are recounted after excluding exponent 64. Every retained pole pattern
already avoids both 64 and 192. Here is the latter assertion without a numerical
assumption about a field. Let $A,B$ be the selected nodes in the two oriented
negative-doubling trees, identified through negation, and let $r$ be their root.
Every root-to-leaf path has exactly one selection. Therefore $r\in A$ forces
$A=\{r\}$, and similarly for $B$. Write
$$c=|A\setminus B|+|B\setminus A|,
\qquad c+2|A\cap B|=|A|+|B|=36.$$
If $c<36$, the intersection is nonempty. Selecting either root would then force
both sets to be the root singleton, contradicting size 36. Thus both roots are
absent. This argument applies to every nonempty pattern class with $c<36$,
not just the patterns eventually selected.

For fixed positive palette sizes $K,J$, the exact condition for a uniform gain
$g$ from these two separate serving fibres is
$$Kg\le h,\qquad Jg\le h,
\quad\text{equivalently}\quad g\le\left\lfloor\frac h{\max(K,J)}\right\rfloor.$$
This is achievable by disjoint allocations in each fibre, and necessary for
this specified separate-allocation model. It replaces $(K+J)g\le h+1$ when
the common zeros share the serving fibres. It is not an optimality theorem for
mixed agreements, merged field values, or unrestricted received words.

## One common remainder and one received word

Let $e=S(T)/2\bmod128$ be the normalized expansion phase. Use $e=0$ for
P1 and $e=1$ for P2. Put $z=\zeta^{2e}$. The negative-doubling identity gives
$$L_T(Y)\equiv z(Y^2+Y)\pmod{Y^3-1},\qquad L_T(0)=z^2.$$
Consequently
$$D=Y(Y^3-1),\qquad
R=Y^{36}-(1+z^2)Y^3+z(Y^2+Y)+z^2,\qquad Q_T=(R-L_T)/D$$
are valid with $\deg Q_T\le31$. At the pole,
$$L_T(1)=2z,\qquad L_T'(1)=z\left(36+\sum_i d_i
\frac{1+\zeta^{j_i}}{1-\zeta^{j_i}}\right),\qquad
3Q_T(1)=R'(1)-L_T'(1).$$
Thus the signed opposite label fixes $Q_T(-1)$, and the difference vector
$d_i=a_i-b_i$ fixes $Q_T(1)$. Equality of different symbolic labels in the field
can only help: the construction permits allocating separate sites to equal values.
No converse about label equality is used.

Choose any $h-1$ distinct points of $X^h=\zeta^{64}$ as the roots of a monic
$H$. Each message is $H(X)Q_T(X^h)$, of degree at most $32h-1=k-1$.
On all other ordinary fibres receive $H(x)R(x^h)/D(x^h)$. The only root of
$D$ in $\mu_{256}$ is 1. At the common zeros receive zero. Allocate $g$
positions per selected class in its serving fibre and receive the class's common
value there; assign unused positions arbitrarily.

All selected supports avoid 0, 64 and 128. Each message therefore agrees on
three disjoint sets: its 36 full support fibres, the $h-1$ common zeros, and
its $g$ assigned sites. Distinct supports give distinct locators, hence distinct
quotients, lifted polynomials and evaluated words, since their degrees are below
$n$. Substitution $X\mapsto X/b$ transports the construction to $b\mu_n$.
Repeating the scalar coordinate gives the same list at every positive interleaving
width. Both primes supply the required root of unity and satisfy $D'(1)=3\ne 0$.

## Exact selections

Keep opposite classes with $C=\sum|\Delta_i|\le6$, and pole supports with
$C\ge7$. These collections are disjoint before evaluating any field values.
For an opposite label, $w$ is its population across the four full phases compatible
with $e\bmod32$, **after excluding exponent 64**. Select every label above the
listed cutoff and then keep the indicated full phase. The four integer character
marks from the earlier recurrence give the exact surviving population.
Empty restricted classes can retain unused slots.

The pole recurrence now counts **all** difference patterns with nonempty supports,
through cost 36. A pattern's population below means only its supports with $C\ge7$.
Keep all patterns at the specified full phase with $c<36$ and population above
the cutoff. No partial tie, averaging argument, optimization heuristic, or omitted
high-population shell enters the following certificate.

| Field | $e$ | $g$ | Opposite $w>$ | Opposite labels | Opposite supports | Pole population $>$ | Pole patterns | Pole supports |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| P1 | 0 | 36 | 17,784 | 116,468 | 862,588,390 | 1,046 | 116,257 | 225,481,056 |
| P2 | 1 | 11 | 12,315 | 381,152 | 1,833,953,895 | 597 | 380,756 | 425,852,460 |

The allocation inequalities are checked separately for each fibre. The error count
is $n-(37h-1+g)$. The two support populations add directly, without overlap correction.

For the complete pole census, a table records
$(u,v,t,r,\min(C,7))$ for a fixed difference pattern. Group patterns by their
cost and this entire table, retaining the number of patterns in **each** expansion
phase. At a parent, match the child path counts, choose local bits with the
prescribed difference, and add $|r_L-r_R|$ to the two child costs. The phase is
$$e=(a-b)w_l-e_L+(2^{9-l}-1)e_R\pmod{128},\qquad
w_l=2^{l-2}\ (l\text{ even}),\quad w_l=64\ (l\text{ odd}).$$
The table is identical within a group, but the phase is not presumed identical.
Convolve its phase multiplicities when joining the children. Unique decomposition
into local bits and two ordered child patterns proves the recurrence by induction.
Filter the final table to $(u,v,t)=(1,1,36)$ and $C\ge7$.
Since $\sum|a_i-b_i|\le\sum(a_i+b_i)=36$, this is exhaustive.

The phase convolution uses 256-bit integer digits, with cyclic folding modulo 128.
At most $3^{127}<2^{256}$ patterns can contribute to any digit, including all
intermediate sums. Hence no carry can cross digits. No floating-point Fourier
transform is used. The small-order controls compare the grouped census against
direct support enumeration, including empty shells and phase constraints.

## Sharp pole-pattern marginals and verification

These are the exact maximum populations of a **single symbolic pattern**, across
all phases, with $C\ge7$. Every displayed maximum occurs. Cost two has no support.
They are not upper bounds for merged finite-field values or arbitrary messages.

| Cost | 0 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 1,709,248 | 228,912 | 106,588 | 46,792 | 21,744 | 8,700 | 3,684 | 1,664 | 640 | 288 |

| Cost | 22 | 24 | 26 | 28 | 30 | 32 | 34 | 36 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 100 | 42 | 14 | 5 | 2 | 1 | 1 | 1 |

The [verifier](../../../scripts/probes/quarter_fibre_reserve.py) needs Python 3.12,
the existing probe modules, and less than 12 GiB of address space. It reads no
stored counts. Run from the repository root:

```sh
python3 -B scripts/probes/quarter_fibre_reserve.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterFibreReserve.lean
```

The fast boundary checks can also be run with `--controls`. They compare 138
small censuses at orders 16 and 32, and evaluate eight physical scalar words of
length 8192 over the two literal named primes. Those words put the common zeros
in the new fibre and use the appropriate nonzero phase on P2; expanded-polynomial
evaluation independently checks selected physical coordinates. The production
support partition is compared with the independent antichain count and the earlier
unmarked opposite-class census. Every new Lean theorem has an axiom audit.
The exact tables remain executable mathematical evidence, not Lean axioms.
