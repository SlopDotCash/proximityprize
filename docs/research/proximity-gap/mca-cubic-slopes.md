# A common Taylor coordinate for three possible slopes

A mistake in counting branches can waste most of the available
polynomials. If the slope at a hit has three possible values, it is
tempting to expand separately around all three. But all three tests
have the same two transverse coordinates. In the remaining coordinate
we can recover the slope to **third order**, using only the message
and its first two derivatives. The divisibility conditions for the
three tests now share one polynomial space.

There is a second difficulty. The economical common test, divisibility
by a reducible polynomial, has no additive notion of order in general.
A product of two functions, each missing a different branch, can
satisfy the common test. To divide by an auxiliary factor we must
keep an order for each irreducible branch. The key is to take the
image into all those tests at once. It is the dimension of that
joint image that cancels in successive divisions.

The [weighted vanishing construction in Lemma 3.2 of the abc preprint](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
motivated looking for coordinates in which simultaneous conditions
are cheap. Here the branch orders are elementary valuations in one
fixed characteristic. The recovery uses the existing
[quotient construction](mca-quotient.md) and
[shortened Taylor cuts](sponsor-mca-interpolation-progress.md).
I make no priority claim for weighted interpolation or quotient
cancellation.

## Result

Take the BLS scalar prime $p$, $n=2^{30}$ distinct sites,
$k=2^{29}$, $d=k-1$, $B=\lfloor p/2^{128}\rfloor$ and
$$
                       A_0=553600000.
$$
Fix two scalar received rows $u,v$ and at each site any nonzero
$P_x(T,Y)$ of total degree at most three. Count distinct challenges
$t_i$ admitting a message $f_i$ of degree at most $d$ with a genuine
MCA agreement set, among whose hits at least $A_0$ satisfy both
$$
         f_i(x)=u(x)+t_i v(x),\qquad P_x(t_i,f_i'(x))=0 .
$$
Genuine means that on the full agreement set the two received rows
have no joint explanation by two degree-at-most-$d$ polynomials.
The marked $A_0$ sites need not independently certify this.
Then the number of challenges is at most
$$
                 96209052464302725112055512784989497551
                    <\tfrac58 B.                               \tag{1}
$$
This includes a choice of three affine predictions at every site
by taking a product. It also allows nonsplit cubics, multiplicities
and scalar factors. For any family of more than $B$ labels with
$553650579$ or more hits each, over three eighths of its labels
have at least **50,580** hits escaping the predictions, even if
the predictions were chosen after seeing all the messages.

This is a written result with exact arithmetic verification. It
requires unrestricted derivative dispersion of any overrun in
the sense just quantified. We do not have a way to force enough
predictability in arbitrary witnesses to exclude such an overrun.

## 1. A chart and additive orders

Use $U_j=f^{[j]}(X)$ for the Hasse jets of orders zero through two.
At $x$, put $Z=X-x$, $L=u(x)+Tv(x)$, and introduce
$$
 a=(U_0-L)/Z,\quad b=U_1,\quad c=ZU_2,\qquad
 z_1=3a-2b+c,\quad z_2=-3a+3b-2c,\quad z_3=a-b+c .
$$
The change is invertible over the Laurent ring. At a hit, putting
$a_j=f^{[j]}(x)$, the three input entries are
$$
         (a,b,c)=\sum_{j\ge1}a_j Z^{j-1}
                         \left(1,j,\binom j2\right).
$$
The first three column vectors are a unimodular basis. Consequently
$z_1=a_1+O(Z^3)$, $z_2=a_2Z+O(Z^3)$ and $z_3=a_3Z^2+O(Z^3)$.

Expand an arbitrary polynomial $F$ uniquely as
$$
             \sum_{r,i,j} Z^r z_2^i z_3^j F_{rij}(T,z_1)
$$
in this chart. For every distinct irreducible factor $Q$ of
$P_x(T,z_1)$ use
$$
 \lambda_{x,Q}(F)=\min_{r,i,j}
       (r+i+2j+3\operatorname{ord}_Q F_{rij}),\quad
 \lambda_{x,Q}(0)=+\infty .
$$
These orders are additive under multiplication. Indeed the lowest
parts are Laurent polynomials in the three formal variables
$Z,z_2,z_3$ with an additional variable for the initial form of $Q$,
over the domain $\mathbb F_p[T,z_1]/(Q)$. Their product is nonzero.
On the original polynomial ring the orders are nonnegative. In
particular $U_2=(z_2+3z_3)/Z$ has nonnegative order. At a hit
where $Q(t_i,a_1)=0$, specialization has order at least
$\lambda_{x,Q}$ by the third-order formula. At a constant nonzero
predictor there are no branch conditions and no marked hits.

One derivative will be needed. Since
$\partial_{U_2}=Z(\partial_{z_1}-2\partial_{z_2}+\partial_{z_3})$,
and differentiation in $z_1$ loses at most one factor $Q$,
$$
             \lambda_{x,Q}(F_{U_2})\ge\lambda_{x,Q}(F)-2.      \tag{2}
$$

## 2. Count one image for all branches

A profile $(\nu,c_0,W,V,H)$ permits monomials
$X^a T^e U_0^{b_0}U_1^{b_1}U_2^{b_2}$ with
$$
 l=\sum b_j\le V,\quad e+l\le H,\quad b_1+\tfrac{12}5 b_2\le W,
             \qquad a+dl<\nu A_0 .
$$
The tilt $12/5$ charges the second derivative a little more because
it contributes a negative power of $Z$ before changing the chart.
All caps are additive degrees on products. Denote the last weighted
degree by $\Delta$. For the two profiles below $dV<\nu A_0$.
Let $C,J$ be the sums of $(H-l+1)$ and $l(H-l+1)$ respectively
over jet triples under these caps. The source dimension is
$\nu A_0 C-dJ$.

Locally allow unlimited $X$-degree. The simultaneous kernel requires
all branch orders at least $\nu$. Translate $U_0$ by $L$ and $X$ by
$x$. Both translations preserve the caps other than $\Delta$.
The scaled $Z$-exponent at input is $r=a+b_0-b_2$. First set all
terms with $r<c_0$ to zero, at cost at most
$$
                 R_{\rm in}=\sum_b (H-l+1)(c_0-b_0+b_2)_+ .
$$
For each remaining $r,i,j$ with $r+i+2j<\nu$ put
$q=3\lceil(\nu-r-i-2j)/3\rceil$. A sufficient condition is
$P_x^{q/3}\mid F_{rij}$. This single division works at every branch.
The coefficient space has $z_1$-degree cap $b'=V-i-j$ and total
degree cap $h'=H-i-j$. Multiplication by that power of $P_x$ embeds
the space with both caps lowered by $q$. We have $h'\ge b'\ge q$
by $V\ge\nu-c_0+2$. The codimension is therefore at most the
difference of the two monomial counts, or
$$
            q(H+1-i-j)-\binom q2 .
$$
Write $R_{\rm out}$ for the sum of this expression. This bounds the
image dimension by $R_{\rm in}+R_{\rm out}$ even if some coefficients
cannot occur independently. All local images are finite dimensional
because sufficiently high $Z$ powers lie in the kernel.

| Quantity | Primary | Auxiliary |
|---|---:|---:|
| $(\nu,c_0,W,V,H)$ | $(400,119,244,412,32000)$ | $(3000,894,1830,3093,180000)$ |
| $C$ | 119031095033 | 277567550276480 |
| $J$ | 30829212694636 | 539635470241580206 |
| $R_{\rm in}$ | 4815178465670 | 84421211083556653 |
| $R_{\rm out}$ | 4317591684279 | 73754945734463136 |
| $\Sigma=\nu A_0 C-dJ-n(R_{\rm in}+R_{\rm out})$ | 700900346533099628 | 1429245847576824416257198 |

The positive primary surplus gives a nonzero polynomial. At each
marked hit choose one branch vanishing at the actual slope. The
specialized primary has at least $\nu A_0$ zeros counted with
multiplicity, and degree strictly below this number. Hence it
vanishes identically on every selected message.

## 3. Divide using the individual orders

Factor the primary over $\mathbb F_p(X)$ in the other variables,
and group distinct irreducibles by highest active jet. Work with
primitive representatives in $\mathbb F_p[X]$ so their product
divides the primary in the polynomial ring. Scalar factors count
separately. Assign each remaining label to a vanishing product.
Call a witness of the second-order product regular if the partial
derivative in $U_2$ is nonzero after specialization in the function
field. Such a witness kills exactly one factor, with nonzero
partial derivative, and keeps this property on any subproduct
containing the factor.

Let $G$ be the product of the remaining factors with assigned regular
witnesses. Write $(h,v,w)$ for its actual degrees in the gradings
$e+l,l,b_1+12b_2/5$ and $\delta=\Delta(G)$. Put
$g_{x,Q}=\lambda_{x,Q}(G)$. By (2), for each relevant witness
$$
       \sum_{x\ {\rm marked}}g_{x,Q_i(x)}
                \le\deg_X G_{U_2}(X,t_i,f_i,\ldots)+2A_0
                \le\delta+\gamma,\qquad \gamma=2A_0-d.         \tag{3}
$$
Here the evaluated derivative is nonzero. A slope at a crossing of
branches only needs one choice $Q_i(x)$.

Start with the auxiliary profile. At stage $j\ge0$ reduce the
caps $(H,V,W)$ by $j(h,v,w)$, using the zero space when a cap is
negative. Take the global space with strict cutoff
$\Delta<\nu A_0-j(\delta+\gamma)$, of dimension $S_j$. Take the
direct sum over sites of the local images with unrestricted powers
of $X$, using at a site the simultaneous quotient by
$$
                \lambda_{x,Q}\ge(\nu-jg_{x,Q})_+
                         \quad\text{for every branch }Q .
$$
Write $R_j$ for its dimension. Multiplication by $G$ embeds the next
local images into the current ones. Indeed, separately at every
branch, the multiplied element meets the current cutoff exactly
when the original meets the next one. This proves both descent
and injectivity without a common order for the different branches.

Impose that the global polynomial maps into this embedded subspace.
The codimension is at most $R_j-R_{j+1}$. At each marked site we can
subtract a local multiple of $G$ to obtain the required orders.
That multiple specializes to zero on the witness. Thus (3) gives
at least $\nu A_0-j(\delta+\gamma)$ zeros, exceeding the allowed
degree. All solutions vanish identically on the relevant witnesses.

If every solution is a multiple of $G$ over the function field,
primitivity gives divisibility in the polynomial ring. The quotient
lies under the next caps with the next strict cutoff relaxed by
$\gamma$. Thus its space has dimension at most
$S_{j+1}+\gamma N_{j+1}$, with $N_{j+1}$ the count under those caps
ignoring $X$. If this happens at every stage then
$$
           S_j-R_j+R_{j+1}\le S_{j+1}+\gamma N_{j+1}.
$$
All spaces eventually vanish since $G$ has positive jet degree.
Summing forces $\Sigma_{\rm aux}\le S_0-R_0\le\gamma\sum_{j\ge1}N_j$.
This is the [quotient argument](mca-quotient.md) with the new joint
image in place of an ordinary Taylor quotient.

Suppose $hvw^2>191^4$. For each nonempty stage,
$$
 N_j\le\tfrac5{24}(H+1-jh)(V+1-jv)(W+17/5-jw)^2
      \le\tfrac5{24}(6578-191j)_+^4 .
$$
For the first bound place a unit square at each allowed $(b_1,b_2)$
inside the enlarged right triangle. Bound the two remaining exponent
counts by the first two factors. For the second, the geometric mean
of four nonnegative coordinates is superadditive by Hölder or
weighted AM–GM. Apply it to the four remaining lengths and the four
subtracted lengths, using
$(H+1)(V+1)(W+17/5)^2<6578^4$. Consequently
$$
 24\Sigma_{\rm aux}-5\gamma\sum_{j=1}^{34}(6578-191j)^4
             =144049915562848219974187>0 .
$$
So there is a solution cutting at least one remaining factor properly.
Remove this factor, retaining its auxiliary for counting, and repeat
until either no factors remain or the product has $hvw^2\le191^4$.

## 4. Count all exits

Use the [shortened Taylor proof, Sections 2–4](sponsor-mca-interpolation-progress.md)
with $\theta=2kn/A_0>n-A_0+1$. Hasse normalization only rescales
the jet coordinates by units. For an equation with ordinary index
$b_1+2b_2\le W$, jet degree $\le V$, challenge degree $\le H$ and
$W+1\le V$, the monomial embedding there has degree at most
$$
                 E(H,V,W)=3H(W+1)^2(2V-W-1).
$$
The ordinary index is bounded by the tilted one. The respective
primary and auxiliary bounds are
$E_0=3336429600000$ and $E_a=7884217703700000$.

For clarity, the charged sets are as follows.

* Scalar factors, the products of orders zero and one, and singular
  witnesses of the primary products cost at most
  $4H_0+E_0(V_0+3)\theta^2$. In the cited proof the first proper
  separant cut drops the dimension at least once, even if several
  further derivatives are needed to find a regular equation.
  Each order product is squarefree with positive degree below $p$
  in the highest jet, ensuring that this first cut is proper.
* The removed order-two factors together have degree at most $E_a$
  in the auxiliary embedding. Their product is one hyperplane
  section there since it divides the primary. Cutting each by
  its own auxiliary hyperplane leaves total degree at most $E_a$
  in dimension at most two, by Bézout. Coprimality over the
  function field persists for purposes of proper intersection
  after scalar extension. The original regular differential
  equation still applies to the assigned witnesses. Thus their
  total is at most $E_a\theta^2$.
* For the remaining regular product use its actual ordinary index
  $W'$ and $V'=\max(v,W'+1)$. Since $W'\le\min(w,2v)$,
  $E(h,V',W')\le3h(w+1)^2(2v+1)$. If $w>10$ then $v\ge5$ by
  $w\le12v/5$, and $3(11/10)^2(11/5)<8$ gives at most
  $8\cdot191^4$. For $w\le10$ use $h\le32000$, $V'\le412$ directly
  to get at most $6\cdot32000\cdot412\cdot121<8\cdot191^4$.
  This is the only exit paying $\theta^3$.

Adding the three terms and rounding down gives (1), since
$$
       4H_0+[(V_0+3)E_0+E_a]\theta^2
                  +8\cdot191^4\theta^3<5B/8 .
$$

The [integer verifier](../../../scripts/probes/probe_mca_cubic_slopes.py)
recomputes all coefficients and the final bound.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaCubicSlopes.lean)
checks the change of coordinates through order three, the truncation
identity, the polynomial count difference and the numerical comparisons
from the counts. The existing [quotient lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotient.lean)
formalizes the linear dimension argument. The polynomial realization,
geometric recovery and assembly of the statement remain written.
