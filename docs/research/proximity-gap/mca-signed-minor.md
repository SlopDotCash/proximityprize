# One determinant for the jet quotient and its tangent conditions

At length $n=2^{30}$, tolerance $2^{-128}$, every positive width and
every injective grid in a prime field $p\ge P_{\rm BLS}$, the following
are **written lower bounds on the first failure**. Here $P_{\rm BLS}$
is the BLS12-381 scalar prime.

| Rate | Sufficient agreements $A$ | Safe through | First failure at least | Gain over [capped ranks](mca-capped-rank.md) |
|---|---:|---:|---:|---:|
| 1/8 | 322,310,399 | 751,431,425 | **751,431,426** | 25,601 |
| 1/16 | 214,331,200 | 859,410,624 | **859,410,625** | 58,800 |

The point of the determinant is to use a single degree budget. If we
interpolate coefficient by coefficient, a negative width for one jet
layer is discarded. A determinant compares the sum of the widths with
the contact at the sites. The multiplication map by the surviving
factor product supplies a common denominator for all the maximal
minors. Its degree at infinity is the correction that makes the
signed sum legitimate. The best test here holds the jet cap fixed and
checks the actual degree of the product one integer at a time.

One narrow eighth-rate case also needs derivatives. Charging every row
as if all its letters differentiated jets loses the comparison. A
slightly larger space makes it possible to count the rows by a
downward-closed set of multiindices. The argument below uses the same
determinant for all these rows.

## 1. The signed comparison

Set $K=\mathbb F_p(X)$, $k=n/r$ at rate $1/r$, $D=k-1$, $\gamma=A-D$. Use the scalar projection, original full nonjoint supports, $A$ chosen hits per bad label and strict assignment of [mca-third-quotient](mca-third-quotient.md) §§1–2. Charge pure scalar, lower-order and singular cases by (1) of [mca-higher-variation](mca-higher-variation.md) §2. Retain only assigned regular factors. Their current primitive squarefree product $f$ has nonzero evaluated separant at every pending witness. Deleting factors preserves this for the rest.

Use scalar $Z$ and divided jets $Y_0,\ldots,Y_3$. The caps $C=(H,V,W,L)$ bound total degree including scalar, jet degree $t$, derivative index and exponent of $Y_3$. Let $c=(h,d,w,a)$ be the actual maxima on $f$, and $\delta$ the maximum of site degree plus $Dt$. All five maxima add on products. One has $h\ge d\ge\lceil w/3\rceil$, $w\ge3a$, $\delta\ge dD$, and each assigned factor has weighted degree at least $4D+3$. Write $g_x$ for the site order of $f$ after the chart substitution at $x$. By [mca-adaptive-contact](mca-adaptive-contact.md) §§1,3 the sum $\sigma$ over the chosen hits of any witness satisfies $\sigma\le\delta+\eta$, with $\eta=\gamma$ always allowed. For a single factor one may also take $\eta=\min(\gamma,(\delta-4D)/3)$.

Let $N(C)$ count the allowed monomials over $K$ and $J(C)$ sum their $t$. Use primes on these letters at $C-c$, and put $B=N-N'$, $B_+=N(C+ec)-N(C+(e-1)c)$. Write $R(q;C)$ for the exact local image dimension in [mca-capped-rank](mca-capped-rank.md) (1), zero at nonpositive $q$, and $\widehat C$ for removal of the jet-degree cap $V$ only. Given $e=\mu-1$, $i\ge e$, let
$$
 q_g=(m+i(b-g))_+,\quad M=(m+ib)A-i(\delta+\eta),
 \quad \Lambda=\max_{g\in\mathbb N}
 [R(q_g;\widehat C)-R(q_g-g;\widehat C-c)].
$$
Use $\eta=\gamma$ whenever $e>0$. Here $B$ is a dimension, distinct from the security budget. The sufficient condition is
$$
 \boxed{4[B M+N'\delta-D(J-J')-n\Lambda]-3e\gamma B_+>0.} \tag{1}
$$
It gives a polynomial of caps $C$ over $K$ outside $(f)$ vanishing to order $\ge\mu$ on the regular hypersurface at all assigned witnesses. Only the case $\mu=1$ is needed for products and nonlinear last jets.

Write $S=f_{Y_3}$ and $D_j=S\partial_j-f_j\partial_{Y_3}$ for $j=Z,0,1,2$. Evaluate one ordered word for each multiindex through length $e$ at each witness. For positive $e$ the equation is linear in $Y_3$ and $e<p$. On its regular chart the words have leading operators $S^{|\alpha|}\partial^\alpha$ in the free coordinates, so their common kernel imposes order at least $e+1$. Length zero works without this chart argument. If the conclusion fails, these rows have rank $B$ because multiplication by $f$ accounts for exactly $N'$ dimensions by cap additivity.

Select independent rows greedily in increasing length, decreasing sum of indices ($Z$ has index $-1$), lexicographic multiindex and then witness order. Write $j$ for the number of nonscalar letters in a row of length $l$. The selected rows satisfy
$$
                         \sum j\le 3eB_+/4. \tag{2}
$$
Indeed mark any row independent of all predecessors on the enlarged space $C+(e-l)c$. Every selected row is marked. All marks are independent together on $C+ec$ by restriction, hence number at most $B_+$. Marks at a witness form a down-set. An unmarked row's dependence can be applied to $D_vQ$ for $Q$ on $C+(e-l-1)c$, since differentiation cannot raise a cap and the coefficients fit $c$. Appending the letter preserves the comparisons, and reordering introduces only shorter rows by the free chart description. The appended row remains unmarked. With scalar count fixed at $s$, the marked triples are a down-set of degree at most $e-s$. Their layer densities decrease because removing a coordinate chosen proportionally to its count from a uniform triple gives a uniform triple one degree lower. Their mean degree is therefore at most the full simplex mean $3(e-s)/4$, by adding a slack coordinate and using symmetry. Sum to obtain (2).

Let $E$ be the selected evaluation matrix, $F$ multiplication by $f$. Since $EF=0$ with complementary ranks, complementary maximal minors differ up to sign by a common nonzero ratio $P(X)=\det E_U/(\pm\det F_{U^c})$. It is polynomial because $F$ has full column rank modulo every finite prime by primitivity. At infinity the top weighted part of $f$ still gives injective multiplication. Choosing its nonzero minor and using the product rule on the rows gives
$$
 \deg P\le D(J-J')-N'\delta+\sum(l\delta-(l+j)D).
$$
In detail the row entry in column $u$ has degree at most $Dt(u)+l\delta-(l+j)D$. The top minor on the complementary columns has degree $N'\delta+DJ'-D\sum_{u\notin U} t(u)$.

At a site write $T=X-x$ and use $Y_0=L_x(Z)+TV_0$, $Y_j=V_{j-1}+TV_j$ for $1\le j\le3$, with $L_x$ the received line. This is the same local chart as the one in the capped rank calculation. In divided jets, the last four coordinates of the backward chart can be taken to be $(V_0+TV_1,V_1+TV_2,V_2+TV_3,V_3)$. This integral transformation has determinant one. The hit lifts integrally by the divided jets of $(P_z-L_x(z))/(X-x)$ for witness polynomial $P_z$. Change only selected hit rows to chart tangent words divided by $T^{lg_x}$. Each chart tangent is integral after normalization because all chart partials have order at least $g_x$. Before normalization the chain rule gives $T^2D_j+TD_{j+1}$ for jet letters with $D_3=0$, and $T(D_Z+L'_xD_0)$ for the scalar. Thus the diagonal multipliers are $T^{l+j-lg_x}$, with other terms earlier by the ordering and the span of skipped rows. Triangularity is over the Laurent field. Integrality of the transformed rows follows from the normalized chart operators themselves and does not require integral coefficients in a greedy dependence.

Put $q=q_{g_x}$ and $\bar f$ equal to the chart of $f$. Multiplication by $\bar f$ takes the local image at caps $\widehat C-c$ modulo $T^{(q-g_x)_+}$ injectively into the local image at $\widehat C$ modulo $T^q$. The caps add, and the chart order of a product is the sum of its orders. We quotient the enlarged image by **this specified subspace** and only then restrict to the original columns. Every normalized chart operator preserves the ideal $(\bar f)$ because it kills $\bar f$, and the lift of each hit annihilates that ideal. Consequently the joint image of the changed hit rows modulo $T^q$ has dimension at most $\Lambda$.

One cannot replace this argument with an equality for all truncated multiples. For instance take $L_x=0$, $f=Y_0+T^2Y_3$, $q=2$ and $(H,W,L)=(2,3,1)$ with the jet-degree bound removed. Then $g_x=1$ and $\bar f=TV_0\bmod T^2$. The reduced image modulo $T$ is spanned by $1,Z$, so the specified products span $TV_0,TZV_0$. The image of $Y_0Y_1$ is $TV_0^2$, also a multiple of $\bar f$ in the truncated ring, outside that span. This example addresses only the local algebra.

Choose a unit complementary minor of $F$. If there are $v_x$ changed rows, the corresponding square minor of the changed evaluation matrix has image length at most $(B-v_x)q+\Lambda$ modulo $T^q$, since the other rows contribute at most their full lengths. Its cokernel before reduction has length at least $v_xq-\Lambda$. By Smith reduction this is a lower bound on the order of its determinant. Undo the diagonal row multipliers. After summing over chosen hits and subtracting the degree overhead, one row contributes at least
$$
 (m+ib)A-(i-l)\sigma-l\delta-(l+j)\gamma\ge M-j\gamma.
$$
Here $l=0$ if using reduced $\eta$. Combining with (2) contradicts (1). Each fixed hit set has size $A$, including for derivative rows. Sum the last inequality over the selected rows and deduct at most $n\Lambda$ in total. A nonmultiple of the squarefree product is proper on at least one constituent. Remove such a constituent and recompute when necessary.

## 2. Numerical rows

Intervals in this table include their endpoints. For each integer $d$ test $\delta/D\in[\max(d,u),v]$. If two intervals meet either test may be used. Set $\mu=1$ except in row E2, which has $\mu=n$. Multiply $m,W,L,V,H$ by $\mu$ and use $i=\lfloor\mu i_0\rfloor$. The actual $i$ in E2 is 18127661092044. Row E6 alone uses reduced $\eta$ as in §1.

| Row | $(w,a)$ | $h$ | $d$ | $u,v$ | $m$ | $W$ | $L$ | $V$ | $H$ | $i_0,b$ |
|---|---|---|---|---|---:|---:|---:|---:|---:|---|
| E1 | 6,1 | 2–560 | 2–9 | 9,13 | 400000 | 354358 | 97882 | 990000 | 90000000000 | 17200,5 |
| E2 | 6,1 | 234–560 | 10 | 10,11 | 400000 | 354356 | 97880 | 972580 | 96000000000 | 16882.7,5 |
| E3 | 6,1 | 2–560 | 2–12 | 11,13 | 400000 | 354358 | 97882 | 960600 | 40000000000 | 16000,5 |
| E4 | 5,1 | 2–305 | 15 | 15,16 | 400000 | 425000 | 110000 | 972600 | 40000000000 | 18800,7 |
| E5 | 5,1 | 2–305 | 15–17 | 16,18 | 400000 | 425000 | 110000 | 972600 | 40000000000 | 18000,7 |
| E6 | 6,1 | 2–560 | 2–9 | 4,9 | 400000 | 332333 | 91000 | 960600 | 40000000000 | 16401,4 |
| S1 | 8,2 | 3–1350 | 3–9 | 4,12 | 50000 | 50000 | 11250 | 175000 | 300000000 | 1975,5 |
| S2 | 8,2 | 3–1350 | 10–12 | 4,12 | 50000 | 50000 | 11250 | 165000 | 300000000 | 1925,5 |
| S3 | 8,2 | 3–1350 | 3–14 | 12,15 | 50000 | 51800 | 11200 | 164000 | 300000000 | 1850,5 |
| S4 | 8,2 | 3–1350 | 3–16 | 15,17 | 50000 | 51800 | 11200 | 160000 | 300000000 | 1800,5 |
| S5 | 7,2 | 400–494 | 3–19 | 19,20 | 50000 | 61000 | 11000 | 162000 | 1650000000 | 1985,7 |
| S6 | 7,2 | 400–590 | 3–21 | 20,22 | 50000 | 61000 | 11000 | 160000 | 1000000000 | 1975,7 |

Test all $0\le g\le b+\lceil m/i\rceil$, including the first zero. For each $d,g$ the margin before maximizing the local difference is separately affine in $h,\delta$ on each piece where the formula for $\eta$ is fixed. Indeed $H-h_{\max}\ge\max(V,m+ib+W)$ so all contributing jet layers fit the scalar cap, including the reduced local space since the zeroth exponent is less than $q_g$ there. The enlarged populations also stay in this chamber because $h\ge d$. Use both endpoints of each variable and additionally $\delta=D+3A$ when inside E6, where the two excess formulas meet.

The minimum E2 margin in (1) occurs at $h=234,d=10,\delta=10D,g=5$ and equals

    10514980807887246251295412809917732017881311931535634678905536574869116869885936

Replacing (2) by $\sum j\le eB$ gives a negative comparison there. This only rules out the weaker estimate at these parameters. The degree-ten branch is why the choice of slope matters. The coefficient $N'-iB$ of $\delta$ in the square brackets is close to zero there.

## 3. Paying for the cuts

Here are the precise degree conventions used by the certificate. For an upper bound $g=(x,y,z)$ on the sum of actual triples of factors removed in a round, and common upper caps $u=(H,V,W)$ on their proper auxiliaries, use
$$
 P_5(X,Y,Z)=\frac{360(2XY-Y^2)Z^3-330XZ^4+85Z^5}{216},
 \qquad J_5(\ell;g,u)=D_gD_uP_5(\ell)/20.
$$
The ordinary Segre price is $\lceil4k^3 J_5((x,y,z+2);g,u)\rceil$. The linear price at index five or six is $\lceil(k+2)^3 J_5((x-1,y-1,z-2);g,u)\rceil$. Use the latter for E1–E6, the former for S1–S6 and for uniform removals. In a signed row take $g=(h_{\max},\max(d_{\max},w+3),w)$ and take $u$ from the table **before scaling**. The padding in S1 keeps $y>z+2$. All three unit directions for the actual factor argument give positive values as checked in the probe. Thus pricing can use the indicated upper sum even with different proper auxiliaries under common caps. Total degree, jet degree and index remain additive without using the fourth cap in this price.

For E2 keep multiplicities in the degree estimates of [mca-hilbert-cuts](mca-hilbert-cuts.md) §§2–3 and [mca-capped-rank](mca-capped-rank.md) §3. The linear equation $f=SY_3+F$ gives the fourth jet by a single denominator $S$ since $S$ is independent of $Y_3$. The numerator recurrence of [mca-capped-rank](mca-capped-rank.md) §3 adds at most $(x-1,y-1,z-2)$ per step. The four terminal equations therefore fit the embedding by all monomials under $(k+2)(x-1,y-1,z-2)$. For general removals use the embedding $(x,y,z+2)$, the product with a line for the fourth jet, and the proper graph hyperplane on the separant open. The Segre degree multiplier is four. The terminal equations have section degree at most $k$ by the product recurrence of [mca-hilbert-cuts](mca-hilbert-cuts.md) §3.

For the linear E2 price keep the multiplicities of the section of $f$ cut by the auxiliary $Q$. The double Hilbert difference applies to the scheme closure because the two spaces of multiples vanish modulo the **ideal** $(f,Q)$. In cap $t\ell$ their overlap has dimension at most the population at $t\ell-g_{\rm actual}-u$ by coprimality and additivity, giving the same second difference before reduction. The leading coefficient counts components with their generic lengths. In the regular local ring on $f$, the order of $Q$ equals the local multiplicity of its divisor because the associated graded ring is polynomial and its initial ideal is principal. Thus the section has local multiplicity at least $\mu$ at every selected point.

For a proper cut by $q$ in the maximal ideal $\mathfrak m$ on an integral component with local ring $R$, multiplication by $q$ gives
$$
 \ell(R/(\mathfrak m^j,q))\ge
 \ell(R/\mathfrak m^j)-\ell(R/\mathfrak m^{j-1}).
$$
The leading terms and associativity of multiplicities show that local multiplicity cannot decrease when section weights are retained. Strictness gives rank three for the first three terminal equations at each point with scalar fixed. Generic combinations of the four thus cut properly down to curves through the points. A last proper cut pays with the same degree bound. An integral curve in the common base locus agrees there locally with the smooth solution curve and has multiplicity one at each such point. Persistence on the original strict factor bounds its bad labels by $n-A+1$. For a varying scalar the linearly independent scalar powers through the embedding height give at least that height in curve degree. Multiplying by terminal section degree covers $n-A+1$ in every application. Constant scalar costs one label, and we took only one point per label. Counting each curve with its weight therefore still pays at least $\mu$ per label. Divide the linear price before rounding by $\mu$ with actual scaled $u$, equivalently use the table's unscaled $u$ by linearity. None of S1–S6 needs a multiplicity division.

## 4. Uniform rows and coverage

Use the uniform test in [mca-capped-rank](mca-capped-rank.md) §2 at $V=\lfloor(mA-1)/D\rfloor$. A corner $(x,y,z,t,a_0,\eta)$ gives lower bounds $h\ge x,d\ge y,w\ge z,\delta\ge tD,a\ge a_0$ and contact excess bound $\eta$. Omitted $a_0,\eta$ are $1,\gamma$. The primary requires
$$
 \Sigma=mA N(C)-D J(C)-nR(m;C)>0.
$$
For each corner require $\Sigma$ strictly above
$$
 \eta\sum_{j\ge1}N\big(H-jx,\min(V-jy,\lfloor(mA-1-jtD-(j-1)\eta)/D\rfloor),W-jz,L-ja_0\big).
$$
The division telescope there divides out the actual primitive product when all solutions are multiples, restoring the stricter weighted cutoff at cost at most $\eta$ per remaining monomial. Negative caps give zero, so a proper removal eventually follows. Recompute after deletion. For the transition to $(x,y,z)$ with no padding in the target, take corners
$$
 (x+1,1,3,4),\quad (y+1,y+1,3,y+1),\quad
 (j,j,z+1,\max(4,j)),\quad j=\lceil(z+1)/3\rceil.
$$

| Rate | Role | $m$ | $W$ | $H$ | $L$ |
|---|---|---:|---:|---:|---:|
| 1/8 | Primary | 67 | 64 | 3250 | 16 |
| 1/8 | Early | 121 | 118 | 5000 | 30 |
| 1/8 | Middle | 1200 | 1200 | 45000 | 300 |
| 1/8 | Peel | 2200 | 2112 | 220000 | 528 |
| 1/8 | Tall | 12000 | 11280 | 20000000 | 2820 |
| 1/8 | Quadratic | 24000 | 21960 | 200000000 | 3800 |
| 1/8 | Short | 6000 | 6060 | 112000 | 1515 |
| 1/16 | Primary | 72 | 82 | 6400 | 19 |
| 1/16 | Early | 141 | 164 | 9000 | 38 |
| 1/16 | Middle, height and degree | 5000 | 5750 | 432000 | 1330 |
| 1/16 | Middle, index | 5000 | 5750 | 510000 | 1330 |
| 1/16 | Peel | 12000 | 13680 | 60000000 | 3200 |
| 1/16 | Short | 6000 | 7140 | 204000 | 1640 |

**Eighth.** Use $(3250,160,66)$ for exceptions. Early and Middle leave respective triples bounded by $(1170,57,16)$ and $(560,32,10)$. Peel at $(3,3,8,4)$ leaves $w\le7$. Charge the three rounds on their actual entry bounds $(3250,160,64),(1170,57,16),(560,32,10)$. If two factors remain they have indices $(3,3)$ or $(3,4)$. Use the low-index price (4) of [mca-higher-variation](mca-higher-variation.md) on each. For the mixed pair maximize the index-three price on the height and degree left after the index-four factor, allowing an empty remainder. Twice the largest index-three charge covers the other pair.

For one factor take these alternatives.

* Tall on $(560,32,7)$ uses $(3,3,7,7),(3,3,7,4,1,D),(2,2,6,13),(2,2,5,18)$. The second is used only below $7D$.
* Below $13D$ at index six the degree is at most 12. For $a=2$ use Quadratic on $(560,12,6)$ with $(2,2,6,8,2)$ or below $8D$ with $(2,2,6,4,2,\lfloor4D/3\rfloor)$. For $a=1$ use E6, E1, E2 and E3. The only remaining region has $d=10,h\le233$. Use the direct linear formula of [mca-capped-rank](mca-capped-rank.md) §3 on each actual triple there. Its maximum is 142358951500302571496283918563950375318 at height 233.
* At five use the direct index-five estimate in [mca-hilbert-cuts](mca-hilbert-cuts.md) §3 on upper boxes
  $(305,14),(325,13),(358,12),(393,11),(450,10),(500,9),(560,8)$.
  For each except the last, Short on $(560,32,5)$ has corner $(x+1,y,5,y)$ for box $(x,y)$. Below $18D$ the outstanding triples have $h\le305,15\le d\le17$. Use E4 and E5.
* At three and four use the same direct formula as for pairs.

**Sixteenth.** Use $(6400,229,84)$ for exceptions. Early and Middle leave $(2200,85,22)$ and $(1350,42,10)$. Middle uses its first row for the first two transition corners and its second row for the third. Price the round by the second row since it dominates the first in all three caps. The summed triples for Early and Middle are bounded by $(6400,229,82)$ and $(2200,85,22)$.

Peel if $w=10$, or if $w=8,9$ and $a\ge2$. One removal then leaves $w\le7$, since each factor costs at least three. Use the uniform corners
$$
 (3,3,10,4),\quad (3,3,9,4,2,\lfloor4D/3\rfloor),\quad
 (3,3,9,8,2),\quad(3,3,8,17,2).
$$
The second is used only below $8D$, which forces one factor by the $4D+3$ bound. At index eight with $a\ge2$, necessarily $a=2$. Use S1–S4 below $17D$, also for a product. The common equation and the nonmultiple conclusion suffice here. Charge the maximum of these four signed removals and the uniform one on $(1350,42,10)$. This step is included in the fixed bill even if skipped.

If a pair remains it has index sum at most seven, since $a=1$ forces a singleton. Twice the largest direct price for index three or four covers a pair. For a single factor allow the uniform Peel row again, with the additional corners
$$
 (3,3,7,22,2),\quad(3,3,9,11),\quad(3,3,8,19),\quad
 (3,3,7,25),\quad(2,2,6,28,2).
$$
Short uses
$$
 (600,3,9,4),(560,3,8,4),(590,3,7,4),(650,2,6,4),
 (520,2,6,20,2),(495,2,7,18,2),(515,2,7,17,2),(560,2,7,16,2).
$$
Both use $(1350,42,10)$ for pricing. Allow S5–S6 on a quadratic at index seven. At $h\ge495$, Short covers the part of S5 at $\delta\ge19D$ since $d\ge3$. For every uncovered case use the direct formulas of [mca-capped-rank](mca-capped-rank.md) §3, including the quadratic formula at indices six and seven.

For both rates the verifier enumerates all $3\le w\le7$ or $9$ respectively, $1\le a\le\lfloor w/3\rfloor$, $\lceil w/3\rceil\le d\le32$ or $42$, $d\le h\le560$ or $1350$. It unions the applicable integer intervals from $\max(dD,4D+3)$ up through $P_{\rm BLS}$, larger than the primary weighted cutoff in either case. A reduced integer excess $\eta$ works through $4D+3\eta+2$. Any remaining interval triggers the direct price for that triple. In particular the calculation keeps small degrees when testing the lower limit.

## 5. Ledger and checks

| Rate | Exceptions plus Early, Middle, Peel | Largest last alternative | Spare labels |
|---|---:|---:|---:|
| 1/8 | 11115186475810180099148237011208074122 | 142358951500302571496283918563950375318 | 621049645845904833389998951743075045 |
| 1/16 | 12965555206375319074882185641870391327 | 140978247247172600520305880598975571138 | 151385168410736833634088286055562020 |

The largest last alternatives come from the direct linear case at
$(h,d,w,a)=(233,10,6,1)$ and the direct quadratic at $(494,18,7,2)$.
The pair bounds are 126874437900016307300944448469058662912 and
51715370170548534261545843042447524864. Both totals are below
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
Scalar projection and monotonicity give the stated bounds.

Run [the exact arithmetic check](../../../scripts/probes/probe_mca_signed_minor.py)
via `python3 -B scripts/probes/probe_mca_signed_minor.py`.
The program obtains $N$ from the difference of the strict source sums
at cutoffs $2V+2$ and $2V+1$ with jet weight two. Both include exactly
the layers through $V$. Then $2J=(2V+1)N-S(2V+1)$ for the source sum
$S$. It tests all twelve signed rows, thirteen uniform rows, 42 strip
comparisons, the remaining degree ranges and the final counts.
It also checks that the weaker derivative debit fails at the E2 minimum.

The argument uses the cited written geometric inputs. The arithmetic
certificate does not verify those inputs in Lean. Neither rate has a
matching failure witness here.
