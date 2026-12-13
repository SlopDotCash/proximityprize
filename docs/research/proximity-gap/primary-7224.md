# Half-rate degree and grade bounds at 722,400,000 agreements

Take an injective grid of length $n=2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, any positive interleaving width, one centre and
message degree at most $D=2^{29}-1$. Put $A=722400000$ and
$\gamma=A-D+4=185529093$. Suppose more than
$\lfloor p/2^{128}\rfloor$ messages have at least $A$ agreements.
After scalar packing **one irreducible fourth-order equation** $H$
carries at least
$$
 R=146759943553630590310599705471681762236
$$
distinct regular trajectories with four independent Taylor tail
differentials. The following **55 triples** of last degree $q$,
derivative weight $w$ and total jet degree $d$ remain possible.

| $q$ | $w=8$ | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|
| 1 | 21–35 | 24–33 | 22–30 | 22–26 | 22 |
| 2 | | | 22–30 | 22–26 | 22 |

Let $\mu$ be the maximum of $3t+2x$ on monomials of $H$, where $t$
is total jet degree and $x$ is degree in the positive slots. Since
$x\le w$ and a term attains degree $d$, we have
$0\le\mu-3d\le2w$. The table sharpens the upper bound for ten
pairs, for **either** last degree in the opening table.

| Weight | Degrees in descending order | Corresponding upper bounds on $\mu-3d$ |
|---:|---|---|
| 8 | 35 | 10 |
| 9 | 33, 32 | 4, 13 |
| 10 | 30, 29, 28 | 5, 14, 19 |
| 11 | 26, 25, 24 | 11, 17, 21 |
| 12 | 22 | 4 |

These are written necessary conditions. Terminal population estimates
for the 55 triples are separate.

## A single support for every last degree

Apply the [residual census](residual-synthesis.md) at $722000000$
agreements. This gives $H$ and the full population $R$, with 268
triples before the new cuts. Every remaining word still has at least
$A$ agreements. Use the [cofactor witness argument](primary-7225.md#two-choices-of-marking-size)
with order $m=480000$ and the new cutoff $mA$. The same source caps
$(353662,646316,66060,2269006)$ on weight, total degree, last degree
and grade give the same cofactor section bound
$2658162900055927722120465083834651990<R$. A single regular
trajectory outside this section with $A$ marked hits makes $H$
critical at spacing $\gamma$. The resulting restrictions on $H$
preserve all $R$ trajectories.

Use just [row L](primary-7228.md#population-and-cofactor-supports)
with caps $(W,v,c,h)=(353662,645846,66060,2264404)$. Its surplus is
$$
 S=mAZ-DP+U-nR_{\rm loc}=12121088541610331309573277001433569218,
$$
where $Z,P,U$ are the support count and sums of degree and weight,
and $R_{\rm loc}$ is the [local rank](triangular-contact.md#formula).
For a proposed lower bound $(w_0,d_0,1,3d_0+e)$ on the four
corresponding degrees of $H$, count monomials with exponents
$(b,i,j,a,r)$ in slots zero through four and shifts $l\ge1$.
Put $x=i+j+a+r$ and $t=b+x$. The mass $M$ counts all such pairs
of monomial and shift satisfying
$$
\begin{aligned}
 t+d_0l &\le v, & i+2j+3a+4r+w_0l &\le W,\\
 3t+2x+(3d_0+e)l &\le h, & r+l &\le c,\\
 3t+(3d_0+1)l &\le \lfloor 3(mA+W+\gamma)/D\rfloor .
\end{aligned}
$$
The last constraint follows from the
[height refinement](primary-w-half.md#which-factors-can-remain)
since $\Delta(H)+w\ge dD$ and $3\gamma>D$. In the last-slot
constraint $q\ge1$ suffices. Replacing $r+ql$ by $r+l$ can only
increase the count. We use the grade lower bound $3d_0+e$
directly, independently of $q$. Criticality requires $S\le\gamma M$.

## Six degree tests and ten grade tests

First take $e=0$. The following positive margins
$\lceil S/M\rceil-\gamma$ exclude the indicated degrees and all
larger ones by monotonicity. The last test also covers every
larger weight, so the census lower bound $d\ge22$ at weights
thirteen through fifteen removes those rows entirely.

| $w_0$ | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| $d_0$ | 36 | 34 | 31 | 27 | 23 | 22 |
| Margin | 673791 | 2489412 | 2253096 | 895537 | 1877282 | 10997209 |

For each pair in the grade table use its weight and degree and
set $e$ one above the displayed increment. All ten margins are
positive. The smallest is 42473 at $(w_0,d_0,e)=(12,22,5)$, which
excludes grade at least 71 there.

The [verifier](../../../scripts/probes/fourth_order_lists/primary_7224.py)
takes the earlier census as input, checks both count specializations
for each test and returns the surviving triples as `TERMINAL` in
$(q,w,d)$ order. Use `CAPS.get((w, d), 2*w)` for the allowed
increment above $3d$.

    python3 -B scripts/probes/fourth_order_lists/primary_7224.py
