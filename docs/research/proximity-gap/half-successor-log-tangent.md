# Both half-rate pencils are indecomposable

Let n=2³⁰, D=n/4−1=268435455 and H=μₙ over an algebraically closed field K of characteristic p>100n². Let F be a rational function of degree D with three complete simple fibers over 0, 1 and infinity contained in H. Suppose that on **at least D−1 further points of H** it agrees with a rational function R of degree one or two. Then **F has no decomposition U∘T with both degrees greater than one**.

At the first named prime a failure of the half-rate MCA budget at **268,435,457 errors** supplies at least two such pencils. The [joint height bound](half-successor-joint-pencil-height.md) already required at least one indecomposable pencil. Here every triangle with three distinct pair overlaps gives one. With the separate [monodromy classification](half-successor-pencil-monodromy.md), each has natural alternating or symmetric geometric monodromy on all D sheets. The existence of a pair of indecomposable pencils is open. This is a written restriction on a possible failure.

## Why use the fourth set of sites?

Three constant fibers allow an auxiliary function to count each agreement three times. To do this simultaneously, transport one vector field from the power map xⁿ to the pencil. Its logarithmic derivative removes the quadratic term at every unramified grid site. This choice was motivated by the sections on simultaneous contacts and short logarithmic tangent vectors in OpenAI's [December Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex), especially the shared direction in `eq:tan-cong`. We use only function-field calculations below.

The fixed fibers alone leave outer degrees three and five. The companion pencil supplies one more set of contacts, along a moving target. Its entire equation can be built into an interpolation problem at a cost controlled by the degree of R. In the cubic case the count just forces a rational identity. Its diagonal leaves a quartic, and almost all its zeros coincide with critical points of T. That forces a first-order differential equation of small degree. It is this equation that makes the moving contacts incompatible with the fixed ones.

## From the punctured list to the moving target

By the [punctured-list equivalence](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorListEquivalence.lean), putting h₀=n/4, an overrun gives four distinct polynomials Dᵢ of degree ≤2h₀−2 with at least 3h₀−2 agreements each on a common punctured domain of size 4h₀−1. The error sets Eᵢ have size ≤h₀+1 and each pair has union of size ≥2h₀+1 by the root bound.

For clarity, let B₀ be the total shortfall from four sets of size h₀+1 and mⱼ count sites with j errors. Individual incidence and the six union bounds give

    m₂+2m₃+3m₄ = 5−B₀+m₀,
    2B₀+m₀+m₃+3m₄ ≤ 1.

Indeed the union incidences per site are 0,3,5,6,6. Thus B₀=0, m₄=0, and each pair overlaps at most once. Either five or six pairs meet at separate double sites, or three pairs meet at one triple and three at separate doubles.

For any triangle i,j,k with all three intersections distinct singletons, set Qᵢ=Eᵢ∖(Eⱼ∪Eₖ), cyclically. These have size D. The difference Dₖ−Dⱼ has the full 2h₀−2 distinct roots outside Eₖ∪Eⱼ in the punctured domain. After removing the common roots outside the triangle union, its remaining roots are exactly Qᵢ, all simple. The same argument for the other differences gives a pencil F=(Dₖ−Dⱼ)/(Dₖ−Dᵢ) with full simple zero, pole and unit sets Qᵢ,Qⱼ,Qₖ.

Take a second valid triangle i,j,l. Use the same orientation of i,j and write G for its pencil. The private errors of l are unit sites of G and avoid all three F fibers. Set R=F/G. Then F=R there. Exchanging the two triangles gives the converse input. Each zero set is disjoint from each pole set since the common ij overlap is removed. The number of replacements in the two sets gives the exact quotient degree.

| Shape | Valid triangles | Zero and pole replacements together | Private sites of l |
|---|---:|---:|---:|
| Six doubles | 4 | 2 | D−1 |
| Five doubles | 2 | 2 | D |
| Triple and three doubles | 3 | 1 | D |

For five doubles the two off-edge vertices form the missing pair. For the triple, every valid triangle includes the outside vertex, whose deleted overlap changes, and the common vertex from the triple, whose deletion of the triple site stays fixed. For six doubles the extra shared unit site is excluded. Every triangle has a partner, and changing the orientation or choice of common edge just permutes the three target values by a projectivity. This recovers the exact hypotheses from [the four-head classification](first-prime-punctured-four-list.md) and [the two pencils](four-fiber-quadratic-characters.md).

## The map B and the heights used below

Assume F=U(T) with s=deg U>1, m=D/s>1. Both are odd, so m≥3. The three simple fibers supply q=3s complete simple fibers of T on H since local degrees multiply. Choose the target coordinate of T so all its grid values are finite. Let P(z) be the monic product over the q marked values. Set

    u=xⁿ,   L=(u−1)² T'/u',   B=T−2T'/(L'/L).

Logarithmic derivatives are taken in the function field. The expression is defined since L has order two at a simple grid site. A projectivity of T carries B by the same projectivity by substitution, using M''/M'=−2c/(cz+d) for M(z)=(az+b)/(cz+d). Work in a finite target chart at a site of local degree e. The vector (u−1)² ∂/∂u has order two on H, order 1−n at 0 and infinity, and order zero elsewhere. Thus L has order e+1, e−n, or e−1 respectively. Nonzero orders give simple log poles since their absolute values are below p. At order zero T is unramified and the log derivative is regular. Consequently the coincidences B=T are precisely H, the two boundary sites, and the remaining critical points, each with multiplicity e. In particular B has differential vanishing to order ≥e−1 at all critical points in regular charts. If c counts distinct critical points off H and the boundary, the diagonal intersection and total tame ramification give

    deg B = n+m+c ≤ n+3m−2.                                      (1)

Here and below total ramification 2m−2 also follows from the nonzero homogeneous derivative determinant of degree 2m−2, whose local orders are e−1. For a simple grid site put t=T−a and u−1=αt+βt²+γt³+… with α≠0. Then L=(u−1)²/(du/dt)=αt²+O(t⁴). In particular B−a=O(t³), with cubic coefficient (β²−αγ)/α². Only a lower bound of three is used.

B cannot be in K(T). Otherwise d log L would be the pullback of 2 dz/(z−B(z)), writing B(z) for the descended map in a finite target chart. At a boundary image the residue would be 1−n/e. Any nonboundary site of that fiber would give 1±1/f for its local degree f, incompatible since n>e and nf+e<p. If the boundary images coincide the two local degrees must be equal, impossible since they sum to odd m. Otherwise both are totally ramified. After a projectivity T is a multiple of xᵐ, so a complete simple fiber in H implies m divides n, also impossible.

### Large outer degrees need only the fixed fibers

Take l₀=floor(3q/2). There exist constant-coefficient polynomials G,A of degree ≤l₀, not both zero, with (z−a)³ dividing G−aA for every mark. There are 2(l₀+1)>3q unknowns. Then G(T)−BA(T) is a nonzero homogeneous relation after clearing denominators since B is outside K(T). Counting the triple contacts gives

    ceil(9s/2)m ≤ deg B ≤ (4s+3)m+2.

For odd s≥7 the two coefficients differ by (s−5)/2≥1. This is impossible since m≥3. Thus only s=3 or 5 remain, and now m≥53687091.

### Small moving representations

We need two bounds on any identity B=G(x,T)/A(x,T), with coprime G,A of actual maximal bidegrees (h,d), h≤14 and d≤25. An x-independent identity has just been excluded. At every mark a the specialized G−aA vanishes to order ≥3, including at common specialized zeros. Its constant term in z−a vanishes at m>h x-values, hence identically. Divide by z−a and repeat twice by simplicity. Thus (z−a)³ divides G−aA. The nonzero partial determinant GₓA−GAₓ is divisible by P³. Nonvanishing follows by coprimality over K(z) and h<p. Its homogeneous bidegree is (2h−2,2d), the top x-term canceling. The pullback along T vanishes at each critical site to order ≥e−1. Indeed the total derivative determinant there has that order or higher by the property of B, with any common factor contributing twice its order. The subtracted z-derivative term contains dT. This argument uses local frames at poles, so covers infinity as well. No critical site lies above a marked value. After removing P³ the form cannot vanish identically along T, since the graph has irreducible equation of x-degree m. Hence

    2m−2 ≤ 2h−2+(2d−3q)m,    so 2d≥3q+2.                         (2)

Also

    deg B ≥ dm−2dh.                                               (3)

Indeed the z-resultant of the bihomogenized pair is nonzero of x-degree ≤2dh. Actual maximal degrees avoid a shared coordinate factor at infinity. The Sylvester adjugate expresses the resultant times each monomial of degree 2d−1 as a combination of the forms. At each site choose a unit coordinate of T. This bounds every local cancellation order by that of the resultant. The degree before cancellation is h+dm, proving even the stronger bound with an extra h. Equation (2) already ensures d>0.

## Forcing a vanishing identity in both degrees

Let M(x,z)=0 be the cross-multiplied equation U(z)=R(x), of bidegree (ρ,s), ρ=deg R. Over K(x) it is separable in z since R is transcendental and U separable. It is also irreducible over K(x). For a root α, the degree of K(x,α) over K(R) is a multiple of s and ρ and at most sρ, hence sρ since these are coprime. Here $[K(α):K(U(α))]=s$. In particular α'=R'/U'(α)≠0. The coefficients of M have no common x-factor since a coprime representative of R never has simultaneous numerator and denominator zero.

Set l=5s. Seek polynomials A,C of respective bidegree bounds (14,l), (14−ρ,s+1). Define

    G=zA+PMC.

Set the coefficient of $z^{l+1}$ in G equal to zero, and require (z−a)³ to divide G−aA at all q marks. Since the constant term there vanishes already, this costs at most (1+2q)·15 scalar equations. There are 15(l+1)+(15−ρ)(s+2) unknowns. Thus the space of pairs G,A has dimension ≥30−ρ(s+2), since C is recoverable.

Evaluate G−BA homogeneously along (x,T,B), giving sections of degree ≤14+lm+n+3m−2. The q fixed fibers contribute 3qm common zeros counted with multiplicities. The further sites contribute at least sm−1 more since there B=T and M=0. These two sets of sites are disjoint. At a moving contact we need just one zero, even if T ramifies. For s=5 the degree is ≤48m+16 against 50m−1 common zeros. For s=3 the degree is ≤30m+16 against 30m−1 common zeros, so the image has dimension at most 18 whereas the source has dimension at least 20. In both cases take a nonzero pair evaluating identically to zero. A nonzero individual form here cannot vanish on the graph since 14<m, so this is a genuine representation of B.

After removing the gcd, (2) forces d≥24 for s=5, giving deg B≥24m−700>23m+2 by (3), a contradiction. For s=3 it forces d=15. Therefore only a common x-factor could have been removed. It divides C since P and M have no x-content. Use the reduced representation from here on, retaining G−zA=PMC. In particular A is coprime to M over K(x), since a common factor would divide G. We have

    s=3, m=89478485, deg B≥15m−420, c≥2m−424.                     (4)

Indeed (3) gives deg B≥15m−2·15·14. Subtract n+m=13m+4 using (1).

## Recovering a quartic equation

Write T=I/J₀ in coprime degree-m homogeneous coordinates, and W=I'J₀−IJ₀' in their affine source chart. Homogenize W to degree 2m−2. At each of the c critical sites in (4), the diagonal G−zA evaluated on the graph has order at least e≥2. To see this even at a pole, use the homogeneous determinant of the evaluated pair with (I,J₀). Removing a specialized common factor can only lower the order, and the resulting determinant is that of B with T. The factor P has order zero. The form M(x,T) is nonzero and has degree 3m+ρ, with at least 3m−1 zeros on H. Consequently the common finite zero degree of W² and the binary quartic C(x,I,J₀) is at least

    2c−(ρ+1) ≥ 4m−851.

Indeed at each indicated point the contribution to their gcd is at least 2 minus the order of M, with W² vanishing at least twice. Both forms are nonzero, the latter by the graph degree. Their affine ratio a(x)=W²/C(x,I,J₀) has numerator and denominator degrees at most 865 after cancellation since the precancellation maximum is ≤4m+14. We obtain

    (T')² = V(x,T),       V(x,z)=a(x)C(x,z)=J(x,z)/K₀(x),           (5)

with x-degrees ≤1000 and z-degree ≤4. The equality uses the fourth power of J₀ in both homogenizations. C cannot contain M over K(x). Otherwise by primitivity M divides C polynomially. At the ≥3m−1 further sites C would then vanish. Except at ≤865 poles of a this would force T'=0 by (5), impossible since there are at most 2m−2 critical points. Thus at any generic root α of M the value V(x,α) is finite and nonzero.

## A differential identity of small degree

In this section D denotes a derivation. Use a formal w with w²=V and set

    Dx=1,    Dz=w,    Dw=w(Vₓ+wV_z)/(2V).

This preserves the relation and restricts under (z,w)=(T,T') to ordinary differentiation. Put

    v=2wA/(zA−G) − (Vₓ+wV_z)/(2V) − 1/x.

On the graph the first term is L'/L and the second term being subtracted equals T''/T'. Thus v specializes to (n/x)(u+1)/(u−1). The last term −1/x is needed since u''/u'=(n−1)/x. In particular

    Dv = −v/x + (n²/x²−v²)/2                                      (6)

holds on the graph. We now show that it holds in the quadratic field if V is nonsquare, and on the specializing component if V is a square in K(x,z).

Here are details of the lifting assertion. Write E=JₓK₀−JK₀'+wJ_z K₀. Then v=N/L₀ with

    L₀=2xJK₀(zA−G),
    N=4xJK₀wA − x(zA−G)E − 2JK₀(zA−G).

Both have bidegree ≤(2015,20), and w-degrees ≤1 and 0 respectively. Denominators are nonzero generically on the graph by construction. For δ=2JK₀D use δw=wE. Clearing (6) gives

    x²(L₀δN−NδL₀)+2xJK₀NL₀−JK₀(n²L₀²−x²N²)=0.

The left side has degrees ≤(6032,44,2) in x,z,w. Multiply by K₀ and reduce w² to obtain r₀+r₁w with bidegrees ≤(7032,48). The polynomial K₀r₀²−Jr₁² has x-degree ≤15064<m and vanishes on T. It must vanish identically. If V is nonsquare then r₀=r₁=0. Otherwise V=Q² with Q polynomial of degree ≤2 in z and rational in x. Choose its sign so Q(x,T)=T'. A reduced rational square has twice the numerator and denominator degrees of its square root, so Q can be represented with x-degrees ≤1000 and denominator in x alone. Then r₀+r₁Q vanishes identically by clearing its denominator and applying the same graph bound. This proves (6) in the claimed cases.

## Nonsquare V is impossible by the moving pole

Extend K(x) separably to contain α and the two roots ±w₀ of V(x,α). Over z=α the double cover w²=V has two unramified local sheets, with local coordinate t=z−α. In the formal series on either sheet Dt=w−α'. The derivation is regular there since V is a unit. The term (Vₓ+wV_z)/(2V) is regular as well. As zA−G=−PMC, M has a simple root, A and C are units there and P(α)≠0. Hence v has a simple pole on **each** sheet, with leading coefficient b=λ(±w₀) for the same nonzero λ on both sheets.

The $t^{-2}$ coefficients in (6) yield −b(±w₀−α')=−b²/2. Thus

    λ w₀=2(w₀−α'),     −λ w₀=2(−w₀−α').

Adding forces α'=0, a contradiction. This comparison uses the lift of (6) to both sheets.

There is also a direct check of this contradiction. Write v=r+tw with r=−Vₓ/(2V)−1/x and t=2A/(zA−G)−V_z/(2V). The coefficient of w in Dv+v/x+(v²−n²/x²)/2 reduces to

    tₓ+r_z+t(Vₓ/(2V)+1/x+r)=∂ₓ(2A/(zA−G)−V_z/V).

The first fraction inside the derivative has a simple moving pole at α. Its partial derivative has a double pole since α'≠0, whereas the second fraction is regular. In the nonsquare case the coefficient must vanish, which gives the same contradiction.

## Square V is impossible by a critical-value polynomial

Now w=Q(x,z). Its degree at most two in z means the vertical vector field Q∂z is regular even at infinity. Set

    Y=(xv+n)/(xv−n).

It specializes to xⁿ, and (6) gives x D Y=nY. Its bidegree after clearing denominators and reducing is bounded by (4000,30), directly from N,L₀ and Q. It is nonconstant in z since n>4000. Write dᵧ=deg_z Y, so 1≤dᵧ≤30<p. Apply a constant projectivity in z if needed to make infinity unramified over K(x). This preserves the degree bounds and regularity of the vector field. There are infinitely many constant coordinates to choose from.

Write Y=U₀/U₁ with coprime polynomials. A finite nonzero geometric branch value β comes from a finite ramification point θ algebraic and separable over K(x), since θ is a root of the nonzero polynomial Wᵧ=(U₀)_z U₁−U₀(U₁)_z of degree ≤58<p. In a chart with U₁(θ)≠0, the term involving θ' vanishes since Y_z(θ)=0. Thus xβ'=nβ by the differential identity. The primitive irreducible polynomial f(x,t) of β divides

    Res_z(Wᵧ, U₀−tU₁).

This resultant is nonzero since U₀,U₁ have no common root over the generic field and t is indeterminate. It has x-degree at most 58·4000+30·8000=472000 and t-degree at most 58. Differentiating f(x,β)=0 gives f dividing x fₓ+n t f_t by primitivity. The quotient must be scalar, possibly zero, by both degree bounds. But the weights i+n j for the monomials xⁱtʲ are distinct modulo p in this rectangle because 472000<n and 472000+58n<p. Therefore f is a monomial, impossible for a finite nonzero algebraic value.

Thus only zero and infinity may be branch values. Total tame ramification 2dᵧ−2 forces a single point above each, including the degree-one case. Over the algebraic closure of K(x), Y is a dᵧ-th power of a fractional linear function, absorbing its scalar. Return to the original z-coordinate. At every mark a the reduced numerator and denominator of Y agree at all m sites of T=a, since Y(x,T)=xⁿ holds after cross multiplication. Their x-degrees are <m, so they agree identically there and cannot both vanish identically by coprimality. Thus Y(a)=1. The fractional linear function sends at least three distinct constants to distinct dᵧ-th roots of unity, all in K. Hence that projectivity, and Y, are defined over K. Now xⁿ=Y(T) forces n=dᵧ m, impossible since m>1 is odd. This finishes the exclusion.

## A separate quarter-rate consequence

For the quarter successor let T have degree m=n/4−2 with the three full simple targets normalized to the cube roots of unity. The rational map J(z)=z(z³+2)/(2z³+1) fixes those roots with local degree three by factoring J(z)−1 and using equivariance. It fixes 0 and infinity with multiplier two. The only fixed values are these five. If B=J(T) then T(0) must be a center, since the marked fibers avoid source zero. In a centered target chart the leading ratio of B to T at that site is 1−2e/(e−n). Equating to two gives n=3e, impossible since e≤m and p is large. Thus the finite intersection has degree 4m+deg B. With r total ramification over the centers, b their number of distinct preimages on H or the boundary, and c₀ distinct critical preimages elsewhere, its cost is at least 9m+r+b+c₀. This gives c−c₀≥r+b−8 with c as in (1). No labeling or involution hypothesis enters. For the rational triple at the first prime b=0 because a rational projectivity cycling it has no rational fixed point when p≡2 mod 3. Indeed distinct eigenvalues would have quotient a primitive cube root, and a rational eigenline would give both eigenvalues in the field. The antipodal quotient changes the slack to 4 if all labels descend.

This applies to the [quarter-rate split pencil](quarter-split-involution-levels.md). The bound counts distinct critical points outside the two central fibers, H and the boundary. It allows several units of ramification to occur at the same point, so the distinct count can give information beyond a bound on total ramification.

## Checks and remaining work

Run [the probe](../../../scripts/probes/probe_half_successor_log_tangent.py) with `python3 -B scripts/probes/probe_half_successor_log_tangent.py`. It reconstructs three [length-sixteen examples](four-fiber-quadratic-characters.md) and checks all 40 ordered and oriented triangle comparisons. It checks the tangent expansion over both named fields, four auxiliary matrices over the field of order 1801, all 62 possible proper outer divisors, the degree ledger, and the differential formulas on rational jets. The checks use no extrapolation from small fields.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/HalfSuccessorLogTangent.lean) proves the two-stage kernel lemma, the numerical consequences of the degree bounds, the opposite-sheet cancellation and the separation of weights. The geometric input, particularly the pullback orders and the differential lift, is written. Neither part decides the half-rate or quarter-rate MCA test. For an indecomposable pencil of degree 268435455, taking s=1 and m=D in the same interpolation gives a degree allowance of 12D+16 for only 10D−1 forced zeros. The dimension argument forcing an identity no longer applies.
