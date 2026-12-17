# More local multiples at a hit in half-rate Grand MCA

The [per-witness residual quotient](mca-residual-quotient.md) (RQ)
uses only multiples that already fit the interpolation caps.
Here we allow a larger space before multiplication, then subtract an upper
bound on the dimension outside the target. Some of the extra products
necessarily survive. The resulting bounds are written. Lean checks
the dimension implication and the arithmetic indicated in §4.

## 1. Bounds

Keep the hypotheses of RQ. For any injective grid in a prime field, any positive interleaving width, $1\le k\le n/2$, put $A=\lceil sn\rceil$. Count distinct bad scalars of one fixed received pair at $A$ agreements. For every prime the count satisfies $M<2^z n$. For $p>2^c n$ one also has
$$
 M\le \min(a+l\,n,\ 561600n^2+25000000n).
$$

| $s$ | $z$ | $c$ | $a$ | $l$ |
|---:|---:|---:|---:|---:|
| .702444 | 35 | 34 | 727192105227600 | 261302 |
| .7024332 | 46 | 46 | 138552292112322394320 | 12621302 |
| .70243305 | 49 | 49 | 6597189238882013895120 | 37521302 |

At $n=2^{30}$ and tolerance $2^{-128}$ this gives the following sufficient bounds.

| $s$ | sufficient $p$ | $A$ | upper bound on $M$ | first failure at least |
|---:|---:|---:|---:|---:|
| .702444 | $2^{178}$ or larger | 754243502 | 1007762991322448 | 319498323 |
| .7024332 | $2^{195}$ or larger | 754231906 | 138565844132153129168 | 319509919 |
| .70243305 | $2^{201}$ or larger | 754231745 | 6597229527073262229968 | 319510080 |

The first row gains 6,443 errors at the same price as RQ. The other rows trade price for agreement. The larger BLS budget already permits much stronger safety results. No row determines an exact first failure or handles the named $n,2n$ label budgets.

## 2. From packet transport to the interpolation test

The inspiration comes from the common coordinates and robust decoding of §6 and the two enlarged spaces in the Hermite transport argument of §7 of [OpenAI, *The abc conjecture*, December 11, 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L2312-L2928). Here we use just linear algebra. We enlarge the allowed local multipliers, map by multiplication by the known differential factor, and bound the dimension lost on projecting back to the original cap. A site mask is the translation $U=Y-L_x(Z)$, with $T=X-x$. No result on integers, Witt coordinates, or tensor decoder is assumed. The surviving local identities hold at every hit, even if the scalar specialization reduces the order-leading coefficients to zero. Misses need no local guarantee.

Use RQ §§2–4, including scalarization, strict weight, global comparison, the two primary equations, primitive factor reduction, separant and specialization exceptions and per-row residual inequality. We change the proof only for $v=1,b=6$, with $v=\deg_V g$, $b=\lfloor 2w\rfloor$ and $w$ the normalized weight of $g$. The new estimate applies locally at radial sites for $v=1$ whenever the stated parameters fit. Fix a site. Use independent $z,V$ first, with
$$
 U=Tz,\qquad y=V-z,\qquad y=Tz_1
$$
in the final chart. All ranks below count vector spaces over the algebraically closed constant field $K$, with $Z$ still an indeterminate.

For order $q$, cap $h$ in $V$, joint cap $B$ in $(Z,U,V)$, write $I(q,h,B)$ for the ordinary chart image modulo $T^q$. Its dimension is $C_B(q,h)$ of RQ. An alternative description uses layers $T^d$ in the variables $z,V$ **before** setting $y=Tz_1$. Different layers are independent since $T^d y^i$ becomes $T^{d+i}z_1^i$ and $d$ is recovered by subtraction. Thus layer $d$ is read modulo $y^{q-d}$. For total degree $u$ in $(z,V)$ and scalar power $Z^c$, $c+u\le B$, ordinary representatives are
$$
 z^a V^{u-a},\quad \max(0,u-h)\le a\le\min(u,d).
$$
An interval of $N$ exponents has rank $\min(N,q-d)$ for $d<q$. Indeed, set $z=1$ by homogeneity and expand at $V=1$. A common power of $V$ is a unit there, and the remaining consecutive powers starting at zero span all polynomials below degree $N$. This works in every characteristic.

### Enlarged multiplier space

Fix a radial site, so both coefficient polynomials in $g=A_0+B_0V$ have ordinary order at least $m$ in $(T,U)$. Suppose $g$ has joint degree $j\le200$, derivative degree one and order $o=m+1$ in the final chart. At the two radial cases $o=4,5$ we use $m=3,4$. Set $H=h-\lceil q/2\rceil$. For $d$ descending from $\lfloor(q-1)/2\rfloor$, put
$$
 L=q-2d-1,\quad J=L+m-1 .
$$
Keep the consecutive initial segment on which
$$
 (m-1)H-m(m-1)/2-mL>0 .
$$
For the chosen profiles the checks give $d\ge m$, $0\le L<J<H$ on this segment and $B\ge h+200$.

Start from the smaller ordinary image $I(q-o,h-1,B-j)$. For each kept $d$ adjoin the following formal polynomials in the chart.
$$
 Z^c T^{d-m}z^a V^{u-a},\qquad
 0\le c\le B-h-200,\quad d-m<a\le q-d-2,\quad a\le u\le d-m+H-1 . \tag{1}
$$
They are regular on hits since $z=(P(X)-L_x(Z))/T$ there. They need not lift individually to polynomials of the original caps. For the affected $u$, $u\le h-1$ and the smaller ordinary powers run from $0$ to $d-m$. The truncation length is $q-o-(d-m)=q-d-1$. The adjoined interval follows the ordinary one and stays strictly below that length, so every new vector is independent modulo the ordinary image. Per scalar power their number for this $d$ is
$$
 A_d=\sum_{i=1}^{J}(H-i).
$$

Multiplication by $g$ maps this whole space injectively into the unrestricted chart modulo $T^q$ by additivity of order, since the chart is a polynomial ring in the independent variables $Z,z,z_1$ over $K$ with variable $T$. Ordinary products belong to $I(q,h,B)$. We now bound how many extra products can be lost modulo this target.

### Cost of projecting back

In the $T,z,V$ description, a monomial of $g$ with $T$ exponent $a'$ after $U=Tz$ has $(z,V)$ degree at most $a'+1$ because $\deg_Vg=1$. Hence the product of (1) with $g$ in layer $d'$ has total degree $u'\le d'+H$ and scalar degree at most $B-h$. Its joint degree is also at most $B$, since the input has $u\le h-1$ and $j\le200$. At a radial point the ordinary order of both coefficients of $g$ is at least $m$, so **$d'\ge d$**. This last fact is necessary to start the leakage count at the lowest kept layer.

For $\lceil q/2\rceil\le d'<q$, the target interval spans the whole truncated homogeneous piece. For $u'\le d'$ this follows since $h\ge\lceil q/2\rceil$ and either all powers fit or there are $h+1\ge q-d'$ of them. For $u'>d'$ the lower endpoint is at most $d'-\lceil q/2\rceil$, leaving at least $q-d'$ powers. For $d'<\lceil q/2\rceil$, one has $u'\le h$ so the interval starts at zero. At $u'=d'+i$ with $1\le i\le H$, at most $\min(i,q-2d'-1)$ dimensions escape. Lower $u'$ cost nothing. Such layers are all within the kept segment because $d'\ge d$. The total lost per scalar power in layer $d$ is thus at most
$$
 E_d=\sum_{i=1}^{H}\min(i,L)=\sum_{i=1}^L(H+1-i).
$$
We have $A_d-E_d=(m-1)H-m(m-1)/2-mL$, explaining the test. In the finite-dimensional space of truncated jets with joint cap $B$, the sum of the ordinary target and the product space has dimension at most the target dimension plus this loss over all layers and scalar powers. Subtracting it from the sum of the two dimensions shows that the intersection has dimension at least
$$
 C_{B-j}(q-o,h-1)+D_o,\qquad
 D_o=(B-h-199)\sum_d A_d-(B-h+1)\sum_d E_d . \tag{2}
$$
In particular we pay the larger scalar range on the output. For each member of the intersection the chart identity is polynomial modulo $T^q$. Specialize a label and substitute the actual regular $z$ and $z_1=z'$ at a hit on $g$. The right side vanishes modulo $T^q$ because $g$ vanishes identically on the witness. We use no denominators in $Z$ and do not choose a favorable subset of witnesses. This proves that the local cost $G(q,o)$ in RQ (2) may be reduced by $D_o$ on the indicated radial sites.

## 3. Global comparison and prices

Use RQ §5 with $B=300000000$ for all other cases. The verifier replays them at all three $s$. For degree six only, use the following choices. The last columns are value and joint caps for the resulting plane equation.

| $s$ | $r$ | $h$ | $t$ | $B$ | $d_*$ | $j_*$ |
|---:|---:|---:|---:|---:|---:|---:|
| .702444 | 18850 | 10034 | 259 | 300000000 | 80000 | 303000000 |
| .7024332 | 1000000 | 532308 | 13796 | $2^{40}$ | 4200000 | $2^{40}+110000000$ |
| .70243305 | 3000000 | 1596922 | 41389 | $2^{44}$ | 12500000 | $2^{44}+320000000$ |

With $e$ the radial flag, $m=o-e$, $I=o^2-e(o+1)$, put $q=r+tm$ and $W=rs+t\max(0,\mathbb E I-10w+17.5)$. RQ (5) gives $rs\le W\le rs+3t$ and enough hits for each retained witness. Define $C_e(o)=G(q,o)-eD_o$, using $D_o=0$ outside $o=4,5$. Equation (2) gives these discounts in table order.

| $s$ | $D_4$ | $D_5$ |
|---:|---:|---:|
| .702444 | 4839553929411 | 1336439273785 |
| .7024332 | 49423053833168504188 | 13743622596470708240 |
| .70243305 | 7117130018531059599695 | 1979082726716858330790 |

For $U_*=(C_1(5)-C_1(4))/8$ check $C_e(o)\le C_1(4)+U_*(I-11)$ for every allowed order and flag. Use exactly the tangent estimate RQ (6) with $W_0=rs+5t/2$ and $K_*,N_*,E_*$ there. In particular both derivative caps bind at the knots in this range. The checks give $U_*>tK_*>0$ and $N_*+tK_*>11U_*$. The smaller of the endpoint surpluses
$$
 F(W_0,3)-E_*-C_1(4)-4U_*
$$
is respectively $334615231904763/2500$, $2108563777066782181/10$, $332538800632985963781/20$. All are negative at the artificial endpoint $j=0$ if both discounts are deleted with the profiles fixed. The tests remain affine in $j$ since (2) uses a uniform scalar allowance. Thus the endpoint checks apply throughout. Indeed for $x=\mathbb E I-15$ and $u=w-3$, we have $x\le11u$ and $W-W_0\ge t(x-10u)$. The difference above changes by at least $(N_*+tK_*-11U_*)u\ge0$. This is the required strict comparison.

The resultant caps are at most $\lfloor2(rs+3t)\rfloor+5h$ and $B+199h$, covered by the table. RQ §6 and [the surface estimate](mca-surface-rows.md) §6 now apply since $2d_*(d_*-1)<2^c$ and $n/(A-D)<5$. With $P(d,j)=10(d-1)j+dn$ the affine bound is $30P(250,16000)+3P(d_*,j_*)+27600+13802n$. Each large price dominates the old quadratic and cubic prices. The quadratic-in-$n$ estimate uses only the unchanged second primary with $\lfloor44s\rfloor=30$ and the same shortening bounds. Use that estimate through $n=61137,125300425,1002403718$ respectively and the affine one above, or $M\le p$ when $p\le2^c n$. This gives §1 including small lengths.

## 4. Verification and scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPacketProjection.lean)
proves the dimension inequality for an injective multiplication map with
a given bound on the dimensions outside the target, the layer identity,
the scalar correction and the six numerical discounts from their
respective counts. The construction of the map, the layer counts and
the global geometry remain written.

Run `python3 -B scripts/probes/probe_mca_packet_projection.py` to
replay all three profiles, including the unchanged factor comparisons.
The [second check](../../../scripts/probes/probe_mca_packet_checks.py)
independently sums the degree-six layers by polynomial segments and
compares the exact answers. Run it directly with Python 3. It also
tests actual columns for $g=(TV-U)(U+T)^{m-1}+U^{m+1}V+T^{m+1}$
over three characteristics at two orders and both multiplicities.
Those twelve small matrices test the local argument only.
