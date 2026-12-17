# Eighth-rate lists with a ladder of derivatives

Let $n=2^{30}$ and $k=2^{27}$. For any injective evaluation grid
over a prime field of size $p\ge P_{\rm BLS}$, every positive
interleaving width and every centre, at most $\lfloor p/2^{128}\rfloor$
Reed–Solomon words have at least **310,807,316 agreements**. This
gives 762,934,508 safe errors and a **first failure at least
762,934,509**, a gain of 249,067 over [the earlier isolated count](isolated-low.md).
This is a computer-assisted written bound. The exact crossing is open.

The largest term in the count comes from a cubic of degree pair
$(27,17)$. The [separant ladder](separant-ladder.md) bounds its
four-section cost by $20756197/48$ in units of $(k+4)^4$.
The same ladder over a three-dimensional intersection gives a
factor $8/3$ in the primary count. We combine that factor with
[local intersection multiplicity](primary-multiplicity.md).

## Interpolation

Use the [packing and quotient comparison](coupled-incidence.md),
with $A=310807316$, $D=k-1$, $\gamma=A-D+4$, $B=kn/A$ and
$K_i=\sum_{a=0}^i(2B)^a$. The [compressed rank calculation](compressed-contact.md)
on supports $(m,W,v,c)$ gives the following counts. The last three
support entries cap derivative weight, total jet degree and last
degree respectively.

| Quantity | Primary | Small auxiliary | Large auxiliary |
|---|---:|---:|---:|
| Support | (2352,2822,5412,447) | (10500,12600,24360,1932) | (180000,216540,417600,33300) |
| Jets $Z$ | 461092901148531 | 817733398649606615 | 1220463153245252617986626 |
| Total moment $P$ | 1512026281613967835 | 12055257008331710140058 | 308563946471961566698013505695 |
| Weight moment $U$ | 1025150658653577751 | 8114950944783433535582 | 208164366755288429874017553158 |
| Rank $R$ | 122943721144854534 | 961867013579527732854 | 24585736888462788577456730522 |

Use subscript 4 for the primary support and $\ell=27$. The strict
discounted degree cutoff is
$$
 L=1+\left\lfloor\frac{DP_4+nR_4-U_4}{Z_4-1}\right\rfloor
   =726427460095>Dv_4 .
$$
Hence the primary source has dimension $LZ_4-DP_4+U_4>nR_4+L$.
The kernel has rank at least two over the rational function field,
since projection onto one nonzero jet coefficient would inject a
rank-one family into the polynomials of degree below $L$. As in
[the primary cylinder calculation](primary-cylinder.md), the two
[contact division](contact-division.md) margins are
$$
 m_4 A-L-26\gamma=17719,\qquad
 m_4 A-L-25\gamma-4v_4=176585664 .
$$
The first gives multiplicity 27. The second gives multiplicity at
least 26 on the regular factor after cofactor descent in the
low-contact case below. The characteristic exceeds $L+4$, all
Taylor indices through $k+4$, the support degrees and their products
with $\ell$. In particular every primary factor has discounted
degree plus four below the characteristic.

For each auxiliary start at $mAZ-DP+U-nR$. At total degrees
$u=\lfloor(mA+W)/D\rfloor+1$ through $v$, all signed widths are
negative. Since $u>W$, the number $C$ of monomials in each such
layer is constant by the free slot $Y_0$. Recover at least
$C\sum_{t=u}^v(Dt-mA-W)$ by clipping those widths to zero.
The quotient losses keep positive parts on both widths, with
ordinary allowance $\gamma$.

| Auxiliary | $u$ | Lower surplus after recovery |
|---|---:|---:|
| Small | 24315 | 17833969131446696558393221695 |
| Large | 416826 | 465863207884285550133996329122024165 |

## Deletion boundaries

Form the initial squarefree product of all common factors involving
$Y_4$ with minimum primary multiplicity at least 27. Its caps
$(d_0,w_0,q_0)$ are $(200,104,16)$. On the current product of
degrees $(d,w,q)$ the small auxiliary leaves the following possible
total degrees, given as upper limits at consecutive weights starting
at $4q$.

| $q$ | Caps after the small tests |
|---|---|
| 1 | 68,66,64,62,60,58,56,53,51,48,45,41,37,32,26,19,11 |
| 2 | 60,57,55,53,50,47,44,40,36,31,25,18,11 |
| 3 | 49,46,43,39,35,30,24,17,9 |
| 4 | 31,26,20,13,6 |

Test the first excluded total degree at each weight, then
$\lceil w/4\rceil$ at the next weight of each row and $(5,20,5)$.
The 49 margins have minimum 7660612400663663017534631 at
$(63,7,1)$. Monotonicity of ordinary loss in the three degrees
covers every larger triple. Within these caps apply the large
auxiliary at and above the following four boundaries.

| $(d,w,q)$ | Surplus minus loss |
|---|---:|
| $(31,17,2)$ | 5497846513050847667128903029866033 |
| $(34,16,3)$ | 2925698479854382695477673553893764 |
| $(28,17,3)$ | 48351022203848173617386107695 |
| $(23,18,3)$ | 3458236440979977427736195965677004 |

Each successful test gives a proper cut on at least one factor.
Delete such a factor and repeat. At the first large deletion the
whole current product has caps $(35,18,3)$ by the small table
and these four boundaries. Thus all factors deleted with the
large support together have caps $(35,18)$, and the terminal last
degree is then at most two. Enumeration of the remaining triples
with $4q\le w\le4d$, including the empty product $(0,0,0)$,
gives 1,579 possibilities.

## Joint count

Let $(d,w,q)$ now denote the terminal triple. If the **initial**
weight is at most 44, take $(b,t)=(w,44)$. Otherwise take
$(b,t)=(45,104)$. On the complement of the initial product divide
the primary family by all its factors to their actual minimum
multiplicities. These are local units there. The reduced caps
$$
 x=5412-27\min(d,50),\qquad y=2822-27b
$$
follow because the terminal product divides the initial one.
Truncating at 50 only discards part of a known degree reduction.
Set $V=\lfloor2x/27\rfloor$ and $T=\lfloor2y/27\rfloor$.
With $\Phi$ as in [the cylinder estimate](primary-cylinder.md),
use the [multiplicity comparison](primary-multiplicity.md)
with $\rho=11/20$. For every weight subtraction $0,\ldots,20$
and 45, the verifier checks both endpoints of the residual degree
interval and of the factor degree interval. All 370,124 cleared
inequalities hold. Thus the outside charge is
$$
 O=V_4(x,y)K_2+V_3(V,T)K_3+
 \frac{11}{20}\Phi(V,T+1;V,T;V,T)
 \left(\frac83 B^3+K_2\right).
$$

Use the remaining cases of [the three-cut argument](primary-cylinder.md#covering-all-exceptional-words)
with the cheaper deletion cost $J_*$ of [the separant calculation](separant-caps.md).
The following charges are added to $O$.

* Reserve the entire [initial singular locus](conditional-eighth.md#singular-points-on-the-exceptional-product),
  including intersections of distinct factors before any deletions.
  This costs $\Phi(199,t-4;200,t;199,t-4)K_3$. The same allowance
  is harmless if the initial product is empty.
* Every remaining exceptional trajectory solves a unique initial
  factor $H$ regularly. Choose $A$ hit sites $E$. If
  $\sigma_E(H)\le\Delta_*(H)+4$, use the second contact margin and
  [multiplicity during incidence](tangent-caps.md#3-keeping-the-multiplicity-during-incidence).
  This costs $B^3J_*(200,t;5412,2822)/26$ over all such factors.
* Otherwise the [four Taylor rows](saturated-contact.md) are
  independent. On a deleted factor the auxiliary has already
  cut properly to dimension three. The four tail numerators have
  an isolated common zero at each target. On any remaining
  positive-dimensional component through a target at least one
  cuts properly. Choosing one per component and repeating down
  to dimension zero costs at most
  $$
   (k+4)^3\left[J_*(200-d,t-w;24360,12600)
     +\mathbf1_{q<3}J_*(35,18;417600,216540)\right].
  $$
  The first pair bounds the sum of degrees deleted by the small
  support. The indicator follows from the first large deletion.
* For the remaining factors charge $(k+4)^4 T_{\rm sum}(d,w,q)$.
  Compute $T_{\rm sum}$ by [maximizing over partitions](isolated-low.md)
  with the linear and quadratic costs there. For last degrees three
  and four take the smaller of the retained-coefficient cost and
  [the ladder cost](separant-ladder.md), raising each factor's total
  degree cap to at least its weight for the latter. The empty sum
  is zero.

The [verifier](../../../scripts/probes/fourth_order_lists/eighth_ladder.py)
regenerates all three ranks and rounds each rational total up once.

| Initial weight | Maximizing triple | Ceiling |
|---|---|---:|
| At most 44 | $(27,17,3)$ | 149267377940949595550259625577561660544 |
| At least 45 | $(27,17,3)$ | 148865617640559934879280006110830799739 |

Both lie below the minimum budget
154095187621958656428822154526901524485. Run
`python3 -B scripts/probes/fourth_order_lists/eighth_ladder.py`
with assertions enabled. The geometric arguments remain outside Lean.
