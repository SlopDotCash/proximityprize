# Hermite interpolation and stopped comparisons at eighth rate

For $n=2^{30}$ and $k=2^{27}$, on every injective evaluation grid
over a prime field $p\ge P_{\rm BLS}$, at any positive interleaving
width and any one centre, at most $\lfloor p/2^{128}\rfloor$ messages
have at least **310,672,158 agreements**. Thus **763,069,666 errors**
are safe and first failure is at least **763,069,667**. This gains
422 errors over [pricing initial contact](refined-eighth.md). The
argument is a computer-assisted written proof. An exact first failure
and an end-to-end Lean proof remain open.

## Which multiplicity survives

Set $A=310672158$, $D=k-1$ and $\gamma=A-D+4=176454435$.
Pack the rows as in [the previous proof](refined-eighth.md) and mark
exactly $A$ hits on each message. Assume the list is nonempty.
For slots $Y_0,\ldots,Y_4$ use caps $W,v,c,X$ on derivative weight,
total degree, last degree and degree in the four positive slots.
The primary contact order and caps are
$$
                  (m,W,v,c,X)=(2406,2902,5533,454,2490).
$$
This support is closed under taking divisors. The
[Hermite trajectory rank theorem](hermite-trajectory-rank.md) at
multiplicity $\ell=31$ uses the following counts. The verifier
checks the clipped count against [triangular contact](triangular-contact.md)
with an independent rank specialization at 100003.

| Quantity | Value |
|---|---:|
| Monomials $Z$ | 524684822955893 |
| Degree sum $P$ | 1760437097896577726 |
| Weight sum $U$ | 1198872753031497496 |
| Enlarged local rank $R$ | 143043431364791666 |
| $C_*=DP-U+nR$ | 389873579512132603261890090 |
| $L_0=1+\lfloor C_* /(Z-1)\rfloor$ | 743062429967 |

The Hermite penalty is $\frac56(\ell-1)\gamma=25\gamma$. At the
cutoff $mA-25\gamma$ the rank theorem gives at least 2,415,812,284
independent equations. Use its smaller strict discounted cutoff
$L_0$, which leaves $mA-25\gamma-L_0=3421306>0$. We have at least
two equations independent over the rational function field, with
free contact $m$ everywhere and multiplicity 31 on the actual jets.

Take the squarefree product of all common factors involving $Y_4$
of minimum exponent at least 31, with caps $(178,93,14)$ on total
degree, weight and last degree. Away from this product dividing out
the actual minimum powers preserves multiplicity 31, since they are
units locally on those jets. This is where the
[primary compression](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
uses 31. Its compressed caps before subtraction are $(356,187)$.

On a solved regular factor $H$, [contact division](contact-division.md)
under the hypothesis $\sigma_E(H)\le\Delta_*(H)+4$ gives a coprime
cofactor of multiplicity at least 26, since the minimum exponent is
at most $v$ and $mA-L_0-25\gamma-4v=3399174$ lies between zero and
$\gamma$. The population estimate below uses
[differential cuts](sixteenth-cuts.md#the-charts-and-their-costs)
on the regular deleted and retained factors, without assuming this
stronger contact hypothesis or discounting their costs for cofactor
multiplicity.

## Comparing the nine remaining profiles

Use the two [Early and 27 Middle comparisons](refined-eighth.md#deletion-before-the-last-comparison)
with unchanged supports, thresholds and refund rules at the new $A$.
Early leaves $d\le84,w\le24,q\le6$ and has least margin
$2281943176861871898611$ at $(7,25,1)$. Middle has least margin
$538861230422011102466181660765075844484938035/134217727$ at $(33,17,4)$.
Enumeration with $4q\le w\le4d$ gives 2,573 remaining triples,
including the empty product and the same nine exceptions. For a
reducible exceptional product retain a proper partition. For an
irreducible one apply the following comparisons.

Keep the [last parameters](refined-eighth.md#last-parameters) with
$m=8000000$ and raise **each** large-excess threshold $E$ by
$6000000$. Recompute the complete comparison at $e=E$ and use
monotonicity thereafter. Here $e$ is the excess in discounted
degree $\Delta=dD-w+e$ of the remaining product. Through $E$ keep
the previous stopped comparisons, extending the final interval of
each row, with the cubic adjustments below. In particular for
$(28,18,3)$ the endpoints in millions are $0,110,175,356$.

| Triple | $E/10^6$ | Complete margin divided by $mZ$, rounded down |
|---|---:|---:|
| $(35,17,3)$ | 116 | 523 |
| $(29,18,3)$ | 221 | 407 |
| $(30,18,3)$ | 86 | 322 |
| $(24,19,3)$ | 86 | 626 |
| $(27,18,4)$ | 96 | 592 |
| $(13,20,4)$ | 261 | 99 |
| $(14,20,4)$ | 131 | 456 |
| $(28,18,3)$ | 356 | 492 |
| $(34,17,3)$ | 251 | 617 |

For $(34,17,3)$ use the 13 previous long slopes for actual positive
degree $\mu=5,\ldots,17$. Start the long interval at zero for
$\mu\le11$ and at $20000000$ otherwise. Cover the omitted interval
$[0,20000000]$ with the following rows, all with $v=18560000$.

| $\mu$ | $W$ | $c$ | $X$ | Stop $J$ | Slope $b$ |
|---:|---:|---:|---:|---:|---:|
| 12 | 9856000 | 1479000 | 8550000 | 14000 | 102466 |
| 13 | 9856000 | 1479000 | 8500000 | 14000 | 102450 |
| 14 | 9856000 | 1479000 | 8430000 | 14000 | 102428 |
| 15 | 9864024 | 1479200 | 8308800 | 3000 | 108900 |
| 16 | 9856000 | 1479000 | 8090000 | 14000 | 102312 |
| 17 | 9856000 | 1479000 | 8050000 | 14000 | 102246 |

## Retaining the terminal weights

Use the [signed comparison](refined-eighth.md#signed-comparison-with-a-variable-initial-order)
with $B=dD-w+\gamma$, intercept $C$ as there, local order $g$
and step-$j$ threshold $(C-(b+j)g)_+$. Keep the signed source prefix
through $\min(v,\lfloor(mA+W)/D\rfloor)$ and the same width loss,
with one exception. For the short $\mu=15$ row choose the independent
intercept $C=9659632$ and use the fixed source prefix through
$\lfloor(CA-bB)/D\rfloor=18513264$ throughout the interval.
The separant still gives $\sum g_a\le B+e$ on the same marked hits,
so the sum of the thresholds is at least $CA-(b+j)(B+e)$.
Each counted signed width is bounded above by its positive part,
and each omitted width is nonnegative. This choice preserves an
affine source bound even when some counted widths turn negative.
At the terminal step use $L_J=CA-(b+J)(B+e)$ and caps
$(W_J,v_J,c_J,X_J)$ from that comparison. Let $(Z_i,P_i,U_i)$
count the terminal support through total degrees
$$
 t_1=\min(v_J,\lfloor(L_J+W_J)/D\rfloor),\qquad
 t_2=\min(v_J,\lfloor L_J/D\rfloor).
$$
Then the terminal dimension satisfies
$$
 S_J\le (L_J+W_J)Z_1-DP_1-(W_J Z_2-U_2).
$$
Indeed replacing every weight by $W_J$ bounds all positive widths
above, and through $t_2$ even weight zero gives nonnegative width.
We can therefore restore the actual weights there. Apply the
correction separately at both excess endpoints. The true terminal
dimension is convex in $e$ as a sum of positive parts of affine
functions. The width loss is also convex, and the signed source
is affine. Their combined lower bound throughout the interval
therefore follows from the two endpoint estimates.

The verifier checks all 29 stopped comparisons directly at the final
$A$, using upper chords for the initial rank and lower integer
secants for the terminal rank as before. At $g\ge\lceil C/b\rceil$
both ranks vanish. It recounts both ranks for all six short rows at
$g=15,16$ by triangular specialization 100003. The least certified
margin divided by $mZ$ occurs at $\mu=15$, $C=9659632$, $g=15$ and is
$$
 \frac{6641167731015161753933663245610388506849908257}
 {247594157353580477716016445500500028416960000000}>0 .
$$
At $A-1$ this fixed comparison with the same intercept and prefix
fails at $g=15,16$. This only limits the certificate.

## Population

Use $K_2,L_3,L_4,P_1,J_a$ of [eighth cuts](eighth-cuts.md#total-population)
at the new $A$. The outside, singular and prior deletion costs are
bounded by
$$
 V_4(5533,2902)K_2+P_1(356-2d,187-2w)+P_1(178,93)
 +J_{\rm Early}(178-d,93-w)+J_{\rm Middle}(84-d,24-w).
$$
The initial product contains the retained product, justifying the
subtractions. The compression inequalities need both degree endpoints
through 84 at weights 4 through 21. Only the empty product has weight
zero, so there only degree zero is tested. This gives 122,592 checks.

Add the [previous terminal charges](refined-eighth.md#population-and-characteristic),
maximizing the finite Taylor graph sum over partitions at last degrees
one through four, requiring a proper split for retained exceptions.
At last degree five check $d\le8$ and use $5d^5 L_4^4$ after
checking domination of all proper splits. When deleting one of the
nine irreducible exceptions, take the preceding costs at $(0,0)$
and add $4L_3^3\Phi(\max(d,w+1),w+1;d,w;18560000,9900000)$.
All the auxiliary supports fit these caps. Only one final comparison
is charged since $\mu,e$ are properties of the fixed factor.
This already suffices, giving a maximum rounded count of
151900366529088705030743621170275108677 at $(33,17,3)$.

For $(33,17,3)$ and $(23,19,3)$ we can also condition on the
[actual initial weight](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product)
$t$ and the weight $u$ after Early. Enumerate
$w\le u\le\min(t,24)$ and $w\le t\le93$. Each of $t-u,u-w$ is
zero or at least four. Set $x=5533-31d$, $y=2902-31\min(t,89)$.
The cap 89 ensures $y\ge4\ell$. The removed powers justify $(x,y)$
outside the initial product, and the two actual weight drops bound
the stage deletions. Use
$$
 V_4(x,y)K_2+P_1(\lfloor2x/31\rfloor,\lfloor2y/31\rfloor)
 +P_1(178,t)+J_{\rm Early}(178-d,t-u)+J_{\rm Middle}(84-d,u-w).
$$
The additional 233,548 and 221,200 compression checks cover all
these caps. Both maxima over the respective 348 and 207 cases have
$t=u=w$. The overall maximum now comes from $(23,19,3)$, giving
$$
 151619384321865149402462770534465543340
 <154095187621958656428822154526901524485
 \le\lfloor p/2^{128}\rfloor.
$$

The characteristic checks use $6A\ge n$, $7(A-k)\ge n$,
$0<A-D<n/4$, $k>10000$ and the same differential charts. All
starting caps, including twice the primary caps, are below $k-2600$.
The positive cutoffs are bounded by $2mA+9900000$ at $m=8000000$.
These, $10k\cdot18560000$, $k+1300$ and the charged cycle degrees
with their cut multipliers lie below $p$, using
$7^4\cdot10^{44}<2^{250}<p$ as before.

Run the [integer and rational verifier](../../../scripts/probes/fourth_order_lists/hermite_eighth.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/hermite_eighth.py
