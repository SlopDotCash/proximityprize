# A content bound at grade 93 and 358 more safe errors

At length $n=2^{30}$, dimension $k=2^{29}$, every injective grid over
a prime field with $p\ge P_{\rm BLS}$, and every positive finite width,
every received word has at most $\lfloor p/2^{128}\rfloor$ messages
at **722,281,590 or more joint hits**. This gives safety through
**351,460,234 errors** and first LIST failure at least **351,460,235**.
The gain is 358 over
[switching contact](switching-contact.md)
at revision `f1cdb200e1`. This is a written result using
that proof's geometry and fresh numerical certificates. It supplies no
MCA result and no exact failure threshold.

## Reduction

Use $A=722281590$, $D=k-1$, $\gamma=A-D+4=185410683$.
As in the cited proof, scalarize by powers of a transcendental,
preserving all agreements, and retain 722 million of each trajectory's
hits for [residual synthesis](residual-synthesis.md).
Overflow yields a single irreducible primitive fourth-order equation
$H$ with at least $R=146759943553630590310599705471681762236$
regular trajectories among 268 possible triples $(q,w,d)$.
Each retains the original $A$ hits. Use the same separant, independent
tail and proper-section results as in switching contact. Write
$\Delta=dD-w+e$ for discounted degree, $e\ge0$, and
$\mu=\max_H(3t+2x)$ for the grade in total degree $t$ and positive
slot degree $x$. All bounds below are alternatives for this same
population. The cost of each required proper section is below $R$.

## Two primary comparisons

At the degree-31 weight-eleven cut, keep the old support and improve
the height slope to $10/29$. At degree 26, weight twelve, exclude
$\mu\ge94$ outright. Also exclude $\mu\ge93$ if
$e\ge E=\lfloor2D/3\rfloor=357913940$. For this restricted second
test the slope can be **one**.

Here is the height step from
[the quotient argument](late-eleven.md#three-tests).
At deficit $j\ge1$, let $l=\lceil j/\gamma\rceil$.
A polynomial quotient generator after division by $H^l$ satisfies
$Dt+j+l(dD+e)\le mA+W$. Hence for a slope $u/v$ with
$uD\le v(\gamma+e)$, impose
$$
 vt+(vd+u)l\le\left\lfloor v(mA+W+\gamma)/D\right\rfloor
$$
together with the shifted degree, weight, last exponent and grade
bounds. Only the jet-support restriction is used on the rational
span. The new slopes are valid by $10D\le29\gamma$ and
$D\le\gamma+E$. The latter restriction is used only on the indicated
excess branch. In the first row the actual degree and weight may be
larger, and all shifts shown are lower bounds.

| $w,d$ | grade shift | slope | $(m,W,V,c,H_{\rm cap})$ | $\lceil S/L\rceil-\gamma$ |
|---|---:|---:|---|---:|
|11,31|93|10/29|(26000000,19214000,34983000,3595800,122605600)|1409|
|12,26|94|1/3|(20000000,14769060,26902140,2766780,94102130)|352141|
|12,26|93|1|(20000000,14769060,26902140,2766780,94102130)|736715|

Here $S$ is the dimension surplus and $L$ the total shifted monomial
count. The comparison for a trajectory outside the corresponding
cofactor section would force $S\le\gamma L$. As in the predecessor,
the cofactor bounds use the maximum charge over each row's domain.
The last two rows have identical charge
$52920664468411701144496046421871028907$. The first costs
$135716351763242027709850028243660800000$.

## The new grade and the one exceptional pattern

At $(w,d)=(12,26)$ apply the
[weight-specific bands](twelve-weight-specific.md)
to a shortest monomial of top derivative weight, with positive length
$r$ and coefficient $B(X,Y_0)$. Delete ordinate-degree-one groups
as in the moment argument. The retained multiplicity partition $\pi$
has $d_0=r+\sum\pi$, with each multiplicity present at least twice.
The lower grade is $\max(78,3d_0+2r)$. The former cutoff of 93
already covered all lower grades, which are rechecked here.
The newly admitted lower grade 93 can only come from
$(r,d_0)=(9,25),(12,23)$, giving 40 more patterns.
Exactly 39 pass with the unchanged moment prices and at most two
sections. Altogether there are **1,984** moment patterns, 859,195
compressed states and minimum strict moment floor 10,002.

The remaining pattern is $r=9,\pi=1^{16}$. This forces actual grade
93. An omitted group would have to have a multiplicity absent from
$\pi$, hence at least two. The missing degree is just one, so
$B$ has ordinate degree precisely 16 and there are no omitted groups.
The excess is below $E$ by the slope-one comparison. This last fact
makes the **number of sites where the content is a unit** useful.

Write $B$ as content times a single primitive squarefree group with
height $16D+E_1$. Write $h_a$ for the content order at the grid
site $a$. From the discounted degree,
$$
 \sum_a h_a+E_1\le D+e.
$$
Let $C_a$ denote its ordered-pair charge. The discriminant bound
is $\sum C_a\le240D+30E_1$. The Newton contact $g_a$ has the
length-nine loss vector $(9,5,3,2,2,1,1,1,1)$ from the cited
weight-twelve bands. At $h_a=0$ we have $g_a\le16$ because the first
nonzero term of the specialized primitive coefficient has ordinate
order at most 16, and the zero-offset loss is nine. In particular
at least $n-D-E$ sites have this restriction, **including unmarked
sites**. This requires no choice of a common hit set.

For the [signed inequality](signed-7225.md#signed-rows-and-population)
take $(m,W,V,c,H_{\rm cap})=(100000,78696,137768,15834,485330)$.
The multiplier subtracts $(12,26,q,93)$ from the last four caps.
Use source and multiplier moments $(Z,T,U)$ and $(Y,T',U')$ and
respective rank functions $R_M,R_{M'}$. Put
$$
 z=R_{M'}(m)-R_{M'}(m-1),\qquad
 F_0=mA(Z-Y)-D(T-T')+U-U'+(26D-12)Y-n(R_M(m)-R_{M'}(m)).
$$
It suffices that $F_0+eY>z\sum g_a$. With $M=10^9$ and
$v=32207204$, the local calculation gives
$$
 Mzg_a/Y\le Mh_a+vC_a+
 \begin{cases} b_0&h_a=0,\\ b&h_a>0.\end{cases}
$$
For the two rows the replay first bounds the intercept over all
states and next over those with ceiling at most 16. The independent
replay checks the inequality directly at all expanded states,
using the smaller constant whenever $h_a=0$.

| $q$ | $b$ | $b_0$ | Raw floor | Corrected floor |
|---:|---:|---:|---:|---:|
|1|8243553527|7762001672|−9262122|76914940|
|2|8243552559|7762000935|−9305234|76871787|

Since $30v\le M$, it is enough to check
$$
 MF_0>Y\left(240Dv+MD+nb-(n-D-E)(b-b_0)\right).
$$
The floors are the signed surplus divided down by $MY$ without and
with the last saving. In particular **the full missing-degree cost
$MD$ is paid**. For the independent state enumeration, represent
each packet $(u,v')$ by $u+v'$ entries of $u/(u+v')$ and calculate
the pair charge by summing twice the smaller of each unordered pair.
The Newton face vertices give the length losses. A unit-multiplicity
group needs no intermediate repeated-binomial terms. Enumerating
content orders zero through nine suffices since afterwards the
ceiling rises by one per step and $z\le Y$. This gives 6,857 distinct
uncompressed $(g,h,C)$ triples. All tests pass at both last degrees.
One signed section fits inside the previously charged two-section
allowance. The larger alternative cofactor charge still dominates.

The [Lean calculation](../../../ArkLib/Research/ProximityGap/Frontier/ListContentReserve.lean)
proves that the raw comparisons fail and both corrected margins
follow from these local inequalities and the two total budgets.
For the sum, use $b_0+(b-b_0)h_a$ as an upper bound on the
intercept. This works because each positive order is at least one.
The source dimensions, local Newton estimates and geometric extraction
are still required.

## Remaining rows and checks

All other branches use the source choices and pricing argument of
switching contact at the new $A$, with the following numerical change.
For the weight-ten comparison with $r=6$, $\pi=1^{19}$ use the old
moment prices $(8335538506,-20166666667,29000000000,27777773,0)$
and reserve 2,000 instead of 10,000 in each step. The verifier still
checks strict positivity and range overlap. The schedule reaches zero
in 24 sections with minimum normalized surplus 23. Its independent
quadratic check covers 7,945 expanded states. The old 10,000 reserve
failed this pattern. The other switched pattern $r=6,\pi=1^{11}2^3$
uses the same two prices at steps $(2092,3748,6828,12556)/10^7$.
The new caps after the uniform and four shifted sections are
$37373794,29307598,22737747,10518460,0$.

The weight-eight Newton schedules now take 8 and 48 sections. The
degree-22 excess cutoff is 530,627,764. The 1,208 low-weight moment
patterns and 567,386 inherited states are charged with the revised
section count. The 46 weighted degree-25 rows at weight eleven pass.
The tight row has $q=2$ and grade $\max(3t+2x)=88$. Its surplus is
13003614485436353953151131188 with one-hit price
13100101650539934362532069516. Thus an integer floor of zero here is
a strict success. The selected price fails at one fewer hit.

The same disjoint partition has 200 initial and 68 terminal cases.
The largest terminal charge is 8842008222053755196582088673015569117.
The overall maximum is the first primary row above and is below $R$.
This contradicts the extracted population, proving the claimed bound.

## Reproduction

The [production replay](../../../scripts/probes/fourth_order_lists/content_reserve_half.py)
uses only Python's standard library and the checked-in sibling modules
and price tables. The [second pass](../../../scripts/probes/fourth_order_lists/content_reserve_audit.py)
reads the generated JSON. It independently enumerates the two new
Newton cases, checks both changed descent schedules, reconstructs
the new grade census by generating functions, and reassembles all
268 charges. It shares the predecessor's rank counts and written
geometric inputs.

Use Python 3.12 with assertions enabled, from the repository root.
The component checks ran with Python 3.12.14. Allow roughly ten
minutes for three workers on a busy machine. The audit takes seconds.
The report is temporary and need not be committed.

    python3 -B -m scripts.probes.fourth_order_lists.content_reserve_half --jobs 3 --report /tmp/content-reserve-half.json
    python3 -B -m scripts.probes.fourth_order_lists.content_reserve_audit /tmp/content-reserve-half.json

The computation verifies the dimension and price comparisons.
The extracted factor, contact estimates, triangular rank theorem
and geometric population arguments remain written inputs.
