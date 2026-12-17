# Combining unit content and high contact at half rate

At length $n=2^{30}$ and dimension $2^{29}$, **351,463,667 joint list
errors are safe** at tolerance $2^{-128}$ for every injective grid over
a prime field at least as large as the BLS12-381 scalar field and every
positive finite interleaving width. Equivalently, every received word has
at most $\lfloor p/2^{128}\rfloor$ messages at **722,278,157 or more joint
agreements**. This raises the written first-failure lower bound to
**351,463,668**, a gain of 1,000 over [high sites](contact-high-sites.md).

Use $A=722278157$, $D=2^{29}-1$ and $\gamma=A-D+4=185407250$.
Keep the [residual synthesis](residual-synthesis.md) and the
[coefficient census](coefficient-list.md) as in the high-sites proof.
In particular scalarization preserves every agreement. At overflow, a
single primitive irreducible factor has at least
$R=146759943553630590310599705471681762236$ regular trajectories.
Each retains its own $A$ marked sites. Use the same proper sections,
independent tails and separant inequalities. Below $d$ is the equation
degree, $w$ its derivative weight, $q$ the last derivative degree,
$e=\Delta-dD+w$ the excess and $\mu=\max(3t+2x)$ the grade, with
$t$ total jet degree and $x$ the degree in strictly positive jet slots.

## Repricing grade 87 at weight eleven

For $d=25$ the two grade-87 comparisons from high sites were binding.
Keep $W=577460$, take $V=979545$ and use the cut $3t+2x\le3448000$.
Use the following last-slot cap $c$ and order $b-\rho g$.

| $q$ | $c$ | $b$ | $\rho$ | Least strict marking |
|---:|---:|---:|---:|---:|
|1|117135|907472|9523|722277852|
|2|115135|907130|9505|722277015|

Let $C_g$ be the [signed rank debit](joint-boundary-list.md) at contact $g$,
with the inner caps shifted by $(11,25,q,87)$ and the inner order
$b-(\rho+1)g$. In both rows $C_{19}$ is largest and
$p_0=C_{19}-C_{18}>0$. The exact counts at all 37 orders give
$C_{19}-C_g\ge p_0(19-g)$ and $p_0\le Y-\rho(Z-Y)$.
Thus the marked correction is at least $p_0(18A-24D+7)$ after
paying for excess, exactly as in the
[histogram argument](contact-histogram.md). No extra saving from a
second marking is used. The respective corrected surpluses at $A$ are
3983567523282192654412282834170 and 14899561123932640914226158118725.
Both sources fit the previous degree and weight caps. The next largest
degree-25 crossing is 722276059, at grade 85.

## Two height cuts at weight twelve

Use the [height inequality](late-eleven.md#three-tests) on the primary
source $(m,W,V,c,H)=(20000000,14769060,26902140,2766780,94102130)$.
A slope $a/b$ is available whenever $aD\le b(\gamma+e)$.
The mass counts the shifted support satisfying
$bt+(bd+a)l\le\lfloor b(mA+W+\gamma)/D\rfloor$ at shift $l$.

* At $d=27$, $\mu\ge89$, the former slope $1/3$ gives margin
  $-20415$. The [content-reserve slope](content-reserve-half.md)
  $10/29$ is valid since $10D\le29\gamma$ and gives $1054$.
* At $d=25$, $\mu\ge93$ and $e\ge E=2D-\gamma=888334572$,
  slope **two** gives $384266$. Consequently, in treating the
  exceptional squarefree pattern below, one may take $e<E$.

These comparisons use the original primary cofactor charges.
The second is an alternative to the small-excess argument.

## Full-degree content at degree 25

The [exceptional coefficient](initial-degree-bridge.md) has
positive length nine and multiplicity partition $1^{16}$. Thus
$9+16=25$, and there are no omitted groups. Below the high-sites
primary and signed cutoffs its possible grades are 93 and 94.
Write $h_i$ for the content order at grid site $i$, $16D+E_1$ for
the height of the primitive squarefree group and $C_i$ for its
ordered-pair charge. The degree and discriminant budgets are
$$
  \sum_i h_i+E_1\le e,\qquad \sum_i C_i\le240D+30E_1.
$$
The coefficient uses the full degree, so there is no missing-degree
term $D$ in the first budget. At least $n-E=185407252$ sites have
$h_i=0$. This counts all grid sites, independently of the markings.

Take the high-sites squarefree source
$(100000,78696,137768,15784,485330)$. In the notation of
[unit content](content-reserve-half.md), subtract $(12,25,q,\mu)$
from the last four caps, put $z=R_{M'}(m)-R_{M'}(m-1)$ and use
$$
 F_0=mA(Z-Y)-D(T-T')+U-U'+(25D-12)Y-n(R_M(m)-R_{M'}(m)).
$$
Let $M=10^9$, $v=32207204$. At the site with contact $g_i$ use
$$
 Mzg_i\le Y(Mh_i+vC_i+b_i),\qquad
 b_i=\begin{cases}b_0& h_i=0,\\ b&h_i>0.\end{cases}
$$
The length-nine Newton band is $(9,5,3,2,2,1,1,1,1)$.
The 4,814 compressed states and 6,857 independently expanded
states both satisfy the inequality, with $g_i\le16$ when $h_i=0$.
Beyond order nine, increasing the content order adds at most one to
the contact ceiling per step, so $0<z\le Y$ suffices.

| $q$ | $\mu$ | $b$ | $b_0$ | Raw floor | Corrected floor |
|---:|---:|---:|---:|---:|---:|
|1|93|8243420816|7761898779|1482459|90760137|
|1|94|8243414934|7761894073|−45865|89231595|
|2|93|8243419863|7761898016|1456925|90734567|
|2|94|8243413980|7761893310|−71400|89206024|

Since $30v\le M$, summation gives $F_0+eY>z\sum_i g_i$ if
$$
 MF_0-Y(240Dv+nb)+Y(n-E)(b-b_0)>0.
$$
The table divides this surplus by $MY$ and rounds down, omitting
the last term in the raw column. A single signed section suffices.

## Assembly and replay

Use the same disjoint partition as [high sites](contact-high-sites.md).
The 170 primary cases, 16 affine boundary cases, eight upper-weight
cases and six weight-twelve boundary cases leave 68 triples.
The remaining counts are 48 low-weight, six early weight-eleven,
four repriced weight-eleven and ten inherited affine or weight-twelve
comparisons. The 1,208 low-weight moment patterns cover 567,386 states,
with refined schedules of 6, 7, 11 and 12 sections. The weight-eight
schedules use 8 and 49 sections. The degree-22 cutoff is 530794880.
At weight eleven, degrees 22 through 24 require at most 2, 2 and 3
sections. At weight twelve, degrees 25 through 27 have 1,716, 1,945
and 1,569 ordinary moment patterns, using at most 3, 3 and 2 sections.
Their primary margins at grades 96, 94 and 89 are 297641, 435 and
1054. As in high sites, handle actual grades 95, 93 and 88 separately
by the signed comparisons at the corresponding degree. Count all
sections within a schedule, then take the maximum over alternative
branches of the same case. The largest charge among the 68 remaining
triples is 28012746756953663994098525888308147248 and the largest
over all 268 is 135716351763242027709850028243660800000.
Both are strictly below $R$.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ContactContent.lean)
proves the slope inequalities, failure of both uncorrected tests and
the two grade-94 corrected margins from the stated budgets and local
bounds. The [tests](../../../scripts/tests/test_content_high_sites.py)
compare the inputs and reserves with the numerical calculation.
The [probe](../../../scripts/probes/probe_content_high_sites.py)
offers a short check of the changed comparisons and a full census.

```sh
python3 -B -m scripts.probes.probe_content_high_sites --component controls
python3 -B -m scripts.probes.probe_content_high_sites --jobs 1 --report /tmp/content-high-sites.json
```

The cone and Newton counts, coefficient extraction and global reduction
remain computational or written inputs. The exact first failure and
nonjoint MCA remain open.
