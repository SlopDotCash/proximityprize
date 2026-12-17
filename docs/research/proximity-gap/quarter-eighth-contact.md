# Order-eight contact controls the fourth-jet coefficient

**588,136,822 errors are MCA safe** at length $n=2^{30}$, dimension
$k=2^{28}$ and tolerance $2^{-128}$, on every injective grid over every
prime field $p\ge P_{\rm BLS}$, at every positive width. The first failure,
when it exists, is at least **588,136,823**. This adds **3,400** safe errors
to the [filtration extension](quarter-filtration-extension.md).

The new ingredient is a bound on the sites of contact at least eight,
conditional on the fourth-jet coefficient being nonzero. Those sites
annihilate its selected leading coefficient, so their number is bounded
by that coefficient's horizontal degree. This permits a smaller signed
slope without discarding the cost of order eight. If the fourth-jet
coefficient is zero, a weaker contact bound already suffices for the two
remaining discriminant arguments.

The proof uses the inherited written geometry and exact arithmetic.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterEighthContact.lean)
checks the root-count step, the contact implications, the two discriminant
comparisons and the final integer budget. The Taylor elimination and the
complete MCA assembly remain written. The
[verifier](../../../scripts/probes/probe_quarter_eighth_contact.py) checks
the new integer identities, all contact orders and the full terminal traversal.

## 1. Three comparisons on the same factor

Use the strict assignment, original nonjoint supports, projection and
factor selection of [the contact proof](quarter-contact-discriminant.md).
Put
$$
D=k-1,\quad A_0=485643202,\quad G_*=38200,\quad A=A_0-G_*=485605002.
$$
The critical factor has height $171\le h\le214$, jet degree eleven,
derivative index four, joint second/third jet degree one and weighted
degree $\delta=11D+E$, $0\le E\le3D$.

Let $g_x$ be its free Taylor contact at site $x$. Write
$$
\mathcal G=\{x:g_x\in\{6,7\}\},\quad o=n-|\mathcal G|,\quad
a=|\{x:g_x\le3\}|,\quad b=|\{x:g_x\ge7\}|,\quad
c=|\{x:g_x\ge8\}|.
$$
In particular $a,c\le o$. Retain the Base profile with slope 46230 and
value cap 1765000. Two further comparisons use value cap 1769000 and
slopes 42100 and 39000. All other caps are exactly those in the contact
proof, with $(m,H,W,L,U,K,M)=(1000000,125000000000,853600,246000,
492000,405000,831400)$.

The comparison values $T_g$ are measured at $A_0$. Failure to obtain a
proper section at $A$ implies $\sum_xT_{g_x}\le nG_*$. Assume all three
comparisons fail. If any succeeds, use its section. Base gives
$$
E\le500G_*<20000000,\qquad 1700000o\le nG_*,\qquad o<25000000.       \tag{1}
$$
Here are uniform lower bounds for the other two profiles at $E=0$.
The final column is a lower bound for $n$ times the slope in $E$.

| Slope | $g\le3$ | $4\le g\le6$ | $g=7$ | $g\ge8$ | $n\beta$ |
|---:|---:|---:|---:|---:|---:|
| 42100 | 15873000 | 873000 | −803500 | −803500 | 5900000 |
| 39000 | 20996800 | 1548800 | −1429500 | −2764500 | 8830000 |

These are conservative integer bounds. The verifier checks every order
through the first zero rank, at both height endpoints. Each inequality,
after multiplying by its common positive denominator, is affine in $h$ because
$H-214>\max(V,m+6\iota+W)$. Thus the endpoint checks cover the entire
height interval. The independent replay changes the lattice coordinates
and recomputes every rank and both global counts for all four endpoint
profiles.

The first comparison gives
$$
873000n-1676500b+15000000a+5900000E\le nG_*.
$$
Since $n(873000-G_*)>(199/100)D\cdot1676500$, and the coefficients
of $a,E$ exceed respectively two and three times 1676500, it follows that
$$
                    b>\frac{199}{100}D+3E+2a.                    \tag{2}
$$
The second comparison gives the distinct bound
$$
1548800n-2978300b-1335000c+19448000a+8830000E\le nG_*.             \tag{3}
$$
If $c\le E+a$, then (3) implies
$$
                             b>2(D+E+a).                         \tag{4}
$$
Indeed substitute $-1335000c\ge-1335000(E+a)$. The remaining
coefficients of both $E$ and $a$ exceed $2\cdot2978300$, while
$n(1548800-G_*)>2D\cdot2978300$. This retains the order-eight penalty.
We prove the needed bound on $c$ only in the branch that uses (4).

## 2. The nonzero fourth-jet branch

Work over $K_0=\mathbb F_p(Z)$ and write $Q=[v^4]f\in K_0[X,Y]$.
Its weighted degree is at most $7D+E$. In addition to the order-four,
six and seven statements in the contact proof, contact at least eight
implies that every coefficient of $T^i(Y-L_x)^j$ in $Q$ with
$$
                               4i+j<8                            \tag{5}
$$
vanishes. The twelve pairs comprise $i=0$, $0\le j<8$, and
$i=1$, $0\le j<4$.

For an exact certificate, use the same source basis and substitution as
the contact proof,
$$
Y-L_x=Tv-T^2b_2+T^3b_3-T^4e,\qquad B_2=2b_2,\qquad B_3=6b_3.
$$
For each of the twelve targets the verifier constructs an **integer**
linear combination of the output rows below $T^8$ equal to that target
coordinate with coefficient one. Thus this local implication itself
requires no inversion and survives every characteristic. The production
proof still retains its inherited large-characteristic assumptions.
Repeated sparse multiplication independently reproduces every source row
without the multinomial expansion used to generate the certificates.

Suppose $Q\ne0$. Bound (2) is already stronger than $b>D+E+a$.
The degree selection in the contact proof now needs only this weaker bound.

* If $\deg_YQ=7$, take $C=Q$ and $d=7$.
* Degree six is impossible because its leading coefficient has horizontal
  degree at most $D+E$ and vanishes at all $b$ sites of contact at least seven.
* At degree at most five, the coefficients of $Y^5$ and $Y^4$ vanish
  on $\mathcal G$ and have degree at most $3D+E<|\mathcal G|$.
  Hence $\deg_YQ\le3$. The order-four condition gives
  $W_0\mid Q$, where $W_0=\prod_{g_x\ge4}(X-x)$ has degree $n-a$.
  Set $C=Q/W_0$, of weighted degree at most $3D+E+a$.
  At each site of $\mathcal G$, its root $L_x$ has multiplicity at least
  two, and at each high site at least three. Degree two is impossible
  because its leading coefficient has degree at most $D+E+a<b$.
  Degrees one and zero are impossible because all their coefficients
  vanish on $\mathcal G$ and have degree at most $3D+E+a<|\mathcal G|$.
  Thus $d=3$.

In both cases the leading coefficient $c_0(X)$ of $C$ is nonzero and
has degree at most $E+a$. At any site of contact at least eight, (5)
annihilates it. For $d=7$ this uses $i=0$. For $d=3$ it uses $i=1$ and
$$
                     C(x,Y)=Q_X(x,Y)/W_0'(x),
$$
where $W_0'(x)\ne0$ since the grid is injective. Therefore
$$
                                  c\le E+a.                       \tag{6}
$$
The usual root bound proves this over $K_0$. The Lean theorem
`leading_zero_bound` checks that step. Equations (3) and (6) now give (4).
The fourth-power argument applies to $C$ exactly as in the contact proof. The polynomial
$2dc_0c_2-(d-1)c_1^2$ has degree at most $2(D+E+a)$ and vanishes
at all $b$ high sites, so it is zero. On $\mathcal G$ this forces
$dc_0L_x+c_1=0$. Each marked witness has at least $A-o>D+E+a$
hits there and therefore satisfies the rational relation identically.
The original-support argument bounds these labels by $kh+n$.

## 3. The zero fourth-jet branch

If $Q=0$, use (2) without (6) or (4). Set $R=[v^2B_2]f$ and
$S=[vB_3]f$. Retain the local orders and nonlinear discriminant bounds
from the contact proof. When $R\ne0$, its total order is at least
$6(n-o)+b-o$. Using (1) and (2),
$$
4D\bigl(6(n-o)+b-o\bigr)>3n(8D+E).
$$
When $R=0$, $S\ne0$ because the derivative index is four. Its total
order is at least $16(n-o)+3(b-o)$, and
$$
8D\bigl(16(n-o)+3(b-o)\bigr)>15n(9D+E).
$$
For the latter comparison, keep $3E$ in (2). Its coefficient contributes
$72DE$, exceeding $15nE$. At $E=0$ the inequality holds already at
$o=25000000$ and $b=199D/100$. Thus the two discriminant sums still
force a rational factor, without the stronger count (4).

Apply the unchanged Base order reduction by 10000 on the rational
graph. Its uniform local saving exceeds 3800000, and
$$
\frac58\,3800000-\frac{10000D}{1000000+5\cdot46230}>38200.
$$
The section cost and the identity-label cost must both be paid.

## 4. Complete parameters and budget

Relative to the filtration extension, change the primary height and
first entry height from 2140 to **2146**, and extend the degree-nine
band from $9D+15000000$ to **$9D+22000000$**. Keep every other
uniform cap, corner and signed row unchanged. The new contact profile
uses the same maximum clearing caps as the earlier Shift profile, so
the cleared degree remains 6769603186000 and its fee remains
130943175135229584574283704780496000000. Only one successful alternative
is used on the final factor. Charge only its fee.

At $A=485605002$, all uniform tests and all 390 noncritical signed
order entries pass. The complete traversal checks 64,360 triples,
both joint-degree cases and every weighted-degree interval. Of these, 17,755
are direct and 46,605 use sections. The largest preidentity bill is
154067044502453168727606660915992986847 at $(h,d,w)=(565,10,3)$.
Conservatively add $214k+n=58518929408$ to that global maximum to get
$$
154067044502453168727606660974511916255
<154095187621958656428822154526901524485
=\lfloor P_{\rm BLS}/2^{128}\rfloor.
$$
The spare budget is 28143119505487701215493552389608230.
The inherited projection keeps the original nonjoint supports, so this
bounds the true bad-scalar count at every positive width. Monotonicity
gives the stated closed safe error count.

## 5. Reproduction and limits

Run the following commands from the repository root.
```sh
python3 -B scripts/probes/probe_quarter_eighth_contact.py
python3 -B scripts/probes/probe_quarter_eighth_contact.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterEighthContact.lean
```

The second run independently checks every new endpoint rank, all global
counts for those profiles, all 64,360 prefix profiles, eighteen exact
allocation coordinates, 4,424 transverse selection counts, the direct
height-170/171 boundary and the cleared degree. Both runs enforce an
8 GiB address-space bound and require assertions.

The result concerns BLS-and-larger primes at quarter rate. It leaves the
two smaller named primes, the list bounds and the exact threshold open.
The [shaped cubic certificate](shaped-cubic-mca.md) gives a separate
end-to-end Lean guarantee of 576,696,135 safe errors.

The earlier abstract counterprofile with order-six/seven/eight counts
$(536870914,530730634,6140276)$ remains a valid obstruction to discarding
order eight without justification. It has $E=a=0$ and violates (6),
so it cannot arise in the nonzero selected-leading-coefficient branch.
It is not a polynomial or MCA counterexample. The zero-coefficient branch
is handled separately above. The order-eight forcing step alone has
more numerical slack than the complete proof. At gains 50000 and
59650 other signed intervals still fail.
