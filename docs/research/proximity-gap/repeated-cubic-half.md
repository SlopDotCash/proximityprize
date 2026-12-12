# One more discriminant order for the retained linear factor

This refines the [retained $(16,8,1)$ argument](stopped-half.md#the-retained-linear-factor-of-weight-eight)
at $n=2^{30},k=2^{29},D=k-1$ under the same prime-field hypotheses.
It removes the separate grade-57 comparison. The result is a written
bound on this terminal cell only. Other deletions and primary and
outside charges are separate obligations.

## A local constraint on the cubic

Use the [length bands and primitive groups](linear-hit-moment.md#removing-degree-one-groups)
for a shortest weight-eight monomial of positive-slot length $r$.
After removing the degree-one groups suppose $r=6$ and the partition
is $(3,3,3)$. Thus the chosen coefficient is content times $F^3$
times the discarded groups with their multiplicities, where $F$ is
primitive of ordinate degree three. Its roots are simple over an algebraic closure of the
function field, even if $F$ itself is reducible. Write $h$ for the
content order, $a,a+b$ for the minima of $u+j,2u+j$ in $F$ and
$g'$ for contact after subtracting the degree-one contributions and
taking positive part. Strengthen the [diagonal charge](linear-hit-moment.md#a-strict-discriminant-inequality)
to
$$
 C=a(a-1)+b^2+\mathbf1_{\{h=0,\ g'>3(a+b)\}}
               +\mathbf1_{\{(a,b,h,g')=(2,1,1,13)\}}.
$$
Its sum is still at most $6D+4E_F$, where $E_F$ is the excess
of the weighted degree of $F$ over $3D$.

Indeed, in the new state translate the site and ordinate to $T,Z$
and write $F=\sum_{j=0}^3 A_j(T)Z^j$. The minima give orders at
least $2,1,1$ for $A_0,A_1,A_2$, respectively. Primitivity makes
$A_3$ a unit locally. If $A_1$ had order one, $TZ$ would be the
least-$T$ term of total degree two. The least-$T$ term at minimum
total degree in $F^3$ would be $T^3Z^3$. Each discarded degree-one
group has a minimum-total-degree term of parameter exponent zero by
primitivity. If their total ordinary contribution is $\ell$, the
chosen coefficient therefore has a nonzero $T^4Z^{3+\ell}$ term,
including the content of order one. Least parameter exponents on
these faces add, so this coefficient cannot cancel. The length bound
with $L_6(4)=1$ gives
$$
 g\le4+3+\ell+6-1=12+\ell,
$$
contrary to $g'=13$. Thus $\operatorname{ord} A_1\ge2$. The terms
of the cubic discriminant
$$
 A_2^2A_1^2-4A_3A_1^3-4A_2^3A_0-27A_3^2A_0^2+18A_3A_2A_1A_0
$$
have orders at least $6,6,5,4,5$. This pays four instead of three,
disjointly from the old bonus at $h=0$. Translation leaves the
discriminant unchanged, so its original global degree bound applies.

## Two excess bands

Use $t$ agreements, $\gamma=t-D+4$, gap $U=5000000$ and moment
target $Q=45402/100000$. With $m_0$ the sum of retained parts take
$g_0=\max(48,5r+3m_0)$. Below grade 56 take excess threshold
$E=890000000$, lower grade 48 and slope 2. Otherwise take
$E=675000000$, lower grade 56 and slope $8/5$.

For excess below $E$ keep the [stopped moment test](stopped-half.md#choosing-an-excess-threshold-by-grade)
with $Q$ in place of $0.454$. Retain its five replacement rows
and replace four more as follows. The first three rows have scale
factor $100000$ and the last uses actual integers, all for $M=10^8$.
Pair multipliers are in upper triangular order, groups in increasing
order of multiplicity, and evaluation multipliers zero.

| $r$ | Parts | $c,s,q,w$ | Pair multipliers |
|---|---|---|---|
| 6 | $1^9$ | $1730,-2690,11500,60$ | $66$ |
| 6 | $1^3,2^3$ | $4180,-9310,16450,100$ | $0,332,216$ |
| 6 | $3^3$ | $1830,-5880,13370,420$ | $920$ |
| 4 | $1^2,2^5$ | $1784800000,-5019207801,4678769826,20511178$ | $30292214,2137302,22154002$ |

For the cubic row the inequality at marking frequency $p$ becomes
$$
 1.83-5.88p+13.37p^2+0.92C+1.42h-pg'\ge0 .
$$
The verifier checks all 547 allowed combinations through $h=6$
including every integral contact from zero to the stopped ceiling,
by endpoints and any interior minimum on $[0,1]$. Beyond six the
ceiling increases by one per step and the charge is unchanged,
so the increase is at least $1.42-p$. The height constraint reads
$4(0.92)\le3(1.42)$. Summing as before gives the strict moment
bound on tight words after excluding at most 13 polynomial roots.

Use full Linear at large excess. At smaller excess use one eighth of
Linear, $(640000,468600,862180,86900,3019400)$, on the non-tight
words with allowance $\gamma-U$. Use Small on the remaining tight
words with variance $Q-(t/n)^2$. Both take lower grade 48. Low
contact still uses Light with allowance four. These are normalized
margin floors from the [exact verifier](../../../scripts/probes/fourth_order_lists/repeated_cubic_half.py).

| $t$ | Minimum of 233 duals | Grade 48 | Grade 56 | Non-tight | Tight | Light |
|---|---:|---:|---:|---:|---:|---:|
| 723225000 | 8305591 | 7791 | 1256 | 2933 | 3706 | 2231870 |
| 723236500 | 8279317 | 19062 | 12533 | 14203 | 11028 | 2243370 |

The two small-excess [proper high-contact charges](linear-hit-moment.md#population-from-a-proper-high-contact-cut)
plus 13 are below the single Linear charge
$601901635468271523908032247173255026$. Including Light gives
$602753255654021009871739180639129458$.

Run both rows with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/repeated_cubic_half.py

For a separate schedule call `repeated_cubic_half.retained(t)` at its
actual agreement count. It rechecks the cell and returns the high
charge alone for `stronger_linear_half.population` in the caller's
agreement context. Aggregate Light already pays the low-contact cost.
