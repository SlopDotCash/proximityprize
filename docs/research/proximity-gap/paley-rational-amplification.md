# What rational combinations of sites can amplify a Paley bias?

## A proposed route

The [unweighted cross-ratio test](paley-ratio-support.md) discards multiplicities. Its remaining obstacle is cancellation on sets that can be much smaller than $\sqrt p$. One would like to turn two or more independent choices of sites into one new site so that the new sets are eventually large enough for the complete second moment. To carry the original bias along, the new sign should correlate with products of old signs. Even vertex signs chosen after the change of coordinates are acceptable, since the fourth trace controls arbitrary signed rectangles.

There are two different issues. A formula can correlate at a particular input configuration. For amplification by a universal identity we would need it to correlate **in every projective chart**, up to the vertex signs. A common projectivity preserves every old Paley entry up to such signs. This makes a random common projectivity a useful way of testing the proposed identity. We can average over the chart while leaving even very sparse input sets completely arbitrary.

The result below gives cancellation for a large class of rational combinations. It also rules out the proposed universal amplification by two independent sites. The exception for a single difference is essential. The argument extends the [common inversion moment](paley-cross-ratio-moments.md) by keeping a whole matrix of correlations and by testing how the zero sets change under the chart. For comparison, [Hanson](https://arxiv.org/abs/1509.04354) studies character sums on convolutions such as $A+B+C$ in prescribed coordinates. Here one chart is chosen for all the input sets, with a small exceptional fraction of charts. This distinction allows arbitrarily small fixed positive size exponents.

## A criterion using a moving factor

Let $\mathbf x=(x_1,\ldots,x_a)$ and $\mathbf y=(y_1,\ldots,y_b)$ be independent samples from products of arbitrary subsets of $\mathbb F_p$, each set of size at least $n$. The sets may coincide. Use normalized averages. Let $P(\mathbf X,\mathbf Y)$ be a nonzero polynomial of bounded degree. The bounds below are uniform in its coefficients. All dimensions and degree bounds are fixed and $p$ is sufficiently large. Write $\chi$ for the quadratic character, with $\chi(0)=0$.

An irreducible factor over $\overline{\mathbb F}_p$ is **mixed** if it involves a variable on each side. Use the closure of its zero set in the product of projective lines. Suppose at least one mixed factor of odd multiplicity has a zero set that is **not preserved by all simultaneous projectivities**.

For $g$ uniform in $\mathrm{PGL}_2(\mathbb F_p)$, apply $g$ to every site. Let $W(\mathbf x,\mathbf y)$ be any real mask of modulus at most one fixed before sampling $g$. Put
$$
 K_g(\mathbf x,\mathbf y)= W(\mathbf x,\mathbf y)
                     \chi(P(g\mathbf x,g\mathbf y)).
$$
Set the kernel to zero at poles. Then
$$
 \mathbb E_g \sup_{u,v}
   \left|\mathbb E_{\mathbf x,\mathbf y}
      u(\mathbf x)v(\mathbf y)K_g(\mathbf x,\mathbf y)\right|^4
              \ll n^{-1}+p^{-1/2},                                      \tag{1}
$$
where $\mathbb E u^2,\mathbb E v^2\le1$. In particular both weights can depend on $g$. A rational function $P_1/P_2$ with zeros at the excluded denominators can be handled by $P=P_1P_2$, since inversion preserves the quadratic character of nonzero entries.

For $n\ge p^\epsilon$, set $\theta=\min(\epsilon,1/2)$. Outside a fraction $O(p^{-\theta/2})$ of charts the supremum is at most $p^{-\theta/8}$. The same threshold holds simultaneously for any prescribed list of at most $p^{\theta/4}$ tests outside $O(p^{-\theta/4})$ of the charts. This does not permit choosing an unrestricted polynomial or mask after the chart.

### Why the factor survives four copies

Two applications of Cauchy–Schwarz bound the fourth power by
$$
 \mathbb E_{\mathbf x,\mathbf x',\mathbf y,\mathbf y'}
 K_g(\mathbf x,\mathbf y)K_g(\mathbf x,\mathbf y')
 K_g(\mathbf x',\mathbf y)K_g(\mathbf x',\mathbf y').                     \tag{2}
$$
The right side is a normalized sum of squares. [Lean checks this inequality and its summation over a parameter](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAdaptiveTrace.lean). Write $Q$ for the product of the four corresponding polynomials without masks, with independent indeterminates for the four blocks. The designated factor in the first copy cannot occur in the other three. Each lacks at least one of its variables.

Here are the details that allow the use of a **one-variable** character bound in the parameter. On the open chart of projectivities $g(z)=(az+b)/(cz+1)$ use coordinates $a,b,c$ with $a-bc\ne0$. The missing charts have proportion $O(1/p)$. Homogenize each original factor separately in each site and substitute $(aZ+b,cZ+1)$ in that pair of homogeneous coordinates. In the ring with $a-bc$ inverted this is an invertible linear change of the homogeneous variables. Equivalently on the product of projective lines it is an automorphism over the parameter space. The chosen irreducible divisor stays irreducible and distinct from the other divisors. It meets the affine open set where all coordinate denominators are nonzero, since a mixed divisor is not a single coordinate hyperplane. Thus after dehomogenizing it still gives an odd irreducible factor, up to factors of the removed denominators and determinant.

The resulting factor must depend on a parameter. Otherwise the inverse images of the divisor under the generic $g$ would be constant, hence equal to the original divisor by specialization at the identity. Preservation of a given divisor is closed, as one sees by proportionality of the multihomogeneous coefficients. This would imply preservation by the entire group. This argument works over the algebraic closure and does not require the factor to be defined over the prime field.

Choose one parameter $s$ on which this factor depends. Clear denominators of $Q(g\mathbf X,g\mathbf X',g\mathbf Y,g\mathbf Y')$ by multiplying by a sufficiently large **even** power of their product. Neither this operation nor the removed determinant cancels the designated factor. All degrees are bounded. Over the field of rational functions of the other variables the resulting polynomial in $s$ has a root of odd multiplicity. Indeed distinct primitive factors of positive $s$-degree stay coprime by Gauss's lemma and are separable since the degree is less than $p$.

More explicitly, over the algebraic closure of the constants write the cleared polynomial as $C H^2 J$ with $J$ the product of the distinct odd factors of positive $s$-degree and $C$ independent of $s$. Exclude the zeros of $C$, the leading coefficients of $H,J$ and the discriminant of $J$ in $s$. This costs $O(1/n+1/p)$ in the remaining averages by the polynomial zero bound on a product of sets. The bound works for coefficients in an extension field by the same induction on the number of variables. The excluded determinant and coordinate denominators are nonzero polynomials before specialization. Also exclude where any becomes identically zero in $s$, at the same cost. On every other fiber only $O(1)$ parameter values are lost. The cleared polynomial is over $\mathbb F_p$ after specialization and has a nonconstant squarefree part even geometrically. The [squarefree character estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) gives an $O(p^{-1/2})$ normalized sum over $s$ after removing the zeros of the square part. Restricting to invertible matrices changes the normalization by $1+O(1/p)$. The four mask entries are constant in the parameter. This proves (1).

### A single random inversion for affine forms

For a single affine form
$$
         d+\sum_{i=1}^h c_i Z_i,\qquad c_i\ne0,\quad h\ge2,
$$
take any nonempty split of its variables. The same estimate holds with only $g_t(z)=1/(z-t)$ for uniform $t$, **except when $h=2$, $d=0$ and $c_1+c_2=0$**. To see this, its cleared numerator is
$$
      N=d\prod_i(Z_i-t)+\sum_i c_i\prod_{j\ne i}(Z_j-t).
$$
The coordinates $U_i=Z_i-t$ together with $t$ are independent indeterminates. In the Laurent ring in the $U_i$, inversion takes $N$ up to a unit to a linear polynomial. It is irreducible there and no $U_i$ divides $N$. Hence $N$ is irreducible in the polynomial ring as well. It involves every $Z_i$. Its degree in $t$ is $h$ for $d\ne0$, and $h-1$ for $d=0$, $\sum c_i\ne0$. Otherwise its degree is $h-2$ since the coefficient at that power is, up to sign, $\sum_i c_i Z_i$. This proves exactly the exception claimed. The four numerators therefore supply distinct odd factors of positive $t$-degree outside that case, and the same proof applies. In the exception the sign is a fixed difference sign times two vertex signs, so the original signed norm survives puncturing.

For example, after a typical inversion the signs of $x+y-z$ on the transformed sets have power-saving correlation against arbitrary bounded weights on $(x,y)$ and on $z$. This conclusion permits any prescribed bounded mask of the **original triple**, including every product of its old Paley signs. The same proof works against products of bounded weights each omitting at least one of the variables, with the fourth power replaced by $2^h$. Apply Cauchy–Schwarz successively in the complementary blocks to duplicate each variable once. The $2^h$ numerators on the resulting cube are pairwise distinct since each involves all its variables. This last variant requires pointwise bounded weights.

## Two-site amplification

Let $F(\mathbf X)=A/B$ and $G(\mathbf Y)=C/D$ be nonconstant reduced rational functions in disjoint blocks, of bounded degree. The mixed numerator of the new sign is
$$
                         P=AD-BC.
$$
Multiplying by $BD$ only adds factors confined to one side. Each irreducible factor of $P$ is mixed. For example a factor in $\mathbf X$ alone would divide both $A$ and $B$ by linear independence of $C,D$. Each factor depends on **every essential variable** of the two functions. Indeed, expand $A,B$ in an essential variable $X_i$. Two coefficient pairs have a nonzero determinant in the remaining $\mathbf X$ variables. A factor independent of $X_i$ would divide the product of that determinant with $C$ and also with $D$, impossible for a mixed factor. The other side is identical.

The polynomial $P$ is squarefree. A repeated factor would divide $B\partial_i P-P\partial_i B=(B\partial_i A-A\partial_i B)D$, nonzero for an essential $X_i$ since the degrees are smaller than $p$. This too has no mixed factor.

Suppose now that $F$ depends on precisely **two** sites. Then (1) holds for the new sign for every such partner $G$. To prove this it suffices to exclude invariance of the whole zero divisor. Assume it is invariant. Over the algebraic closure take a generic pair $(x_1,x_2)$ of distinct sites and choose $\mathbf y$ with $G(\mathbf y)=F(x_1,x_2)$, away from poles. On the slice with $\mathbf y$ fixed the tangent line in the two $x$ coordinates is the kernel of $dF$. Both partial derivatives are nonzero at a generic pair, so this line is neither coordinate axis.

Every projectivity fixing $x_1,x_2$ sends the configuration to another on the divisor, with the same first pair. For a dense open set of these projectivities the new $\mathbf y$ also avoids poles. The tangent line on the new slice is again the kernel of the same $dF$. Consequently the line is preserved by the derivatives of this stabilizer. In coordinates sending the two sites to $0,\infty$ these derivatives act by $(v_1,v_2)\mapsto(\lambda v_1,\lambda^{-1}v_2)$. Only the coordinate axes are invariant, a contradiction.

When both sides depend on just **one** site, a preserved mixed divisor must be the diagonal, by transitivity on distinct ordered pairs. If all mixed factors are preserved then $AD-BC$ is a scalar multiple of the diagonal equation by squarefreeness. Thus $F=G$ and they are fractional linear, by comparison of degrees. Conversely the common fractional-linear case transports the signs exactly up to vertex and global signs.

The two-site argument really needs its arity hypothesis. Three sites can be sent to the image of a fixed fourth coordinate in their normalized projective chart. Such a map is equivariant, so equality of two of these outputs is an invariant condition. Estimate (1) by itself gives no cancellation for that kernel.

### The exceptional maps in all arities

There is an exact description even for three or more inputs. All mixed factors of $AD-BC$ are preserved if and only if, up to the same fixed projectivity on both outputs, the two maps satisfy one of the following conditions.

* Both are invariant under simultaneous projectivities of the inputs.
* Both are equivariant. In other words, applying any projectivity to all inputs applies that same projectivity to the output.

These assertions are rational identities on the domain of definition. For the forward implication, homogenize $A,B$ with the same degree in each site, taking the larger of their two degrees in that variable, and likewise for $C,D$. No coordinate at infinity becomes a factor of the determinant. For example the coefficient of highest possible degree in $X_i$ is $A_{\rm top}D-B_{\rm top}C$, nonzero by independence of $C,D$. Preservation of the mixed divisors therefore makes the determinant a scalar multiple of itself under every simultaneous $g\in\mathrm{SL}_2$ over the algebraic closure.

As in the [rank-two determinant argument](paley-rational-families.md#the-algebraic-test), the spans of the two pairs of forms are preserved and their transformations are proportional. More explicitly, for the column of evaluations $v=(A,B)^{\mathsf T}$ we have $v(g\mathbf X)=R(g)v(\mathbf X)$ and similarly with $S(g)$ for the second pair. The coefficients of $R,S$ are polynomials in the matrix entries of $g$, as seen by taking fixed linear combinations of coefficients of the transformed forms. The group law holds by linear independence. The determinants are trivial characters. Indeed a polynomial character on an upper or lower unipotent subgroup is a polynomial in one variable with no zeros over the algebraic closure and is therefore constant. These subgroups generate $\mathrm{SL}_2$ by row reduction. The same argument applied to the scalar matrix $R(g)^{-1}S(g)$ shows $S=R$.

For completeness, the representation here is either trivial or the usual two-dimensional representation up to a fixed basis change. Write $D_s=\mathrm{diag}(s,s^{-1})$. In the Laurent expansion $R(D_s)=\sum s^j E_j$ the group law gives pairwise orthogonal idempotents summing to the identity. Thus one can diagonalize with weights $m,-m$, $m\ge0$, by the determinant condition. Write $u(t),v(t)$ for the upper and lower unitriangular matrices with off-diagonal entry $t$. If $m=0$, conjugating $u(t)$ by $D_s$ shows that $R(u(t))$ is constant for $t\ne0$ and hence always the identity. The lower subgroup is conjugate, so the representation is trivial.

If $m>0$, the relation $D_su(t)D_s^{-1}=u(s^2t)$ forces $R(u(t))=u(c t^m)$ by comparison of polynomial coefficients. Here $c\ne0$ since conjugates of the upper subgroup generate. The degree is bounded by the sum of the individual homogenization degrees, smaller than $p$. Additivity of $t^m$ now gives $m=1$ by comparing the coefficient linear in the second summand when $m>1$. Rescale a basis vector so $c=1$. Likewise $R(v(t))=v(bt)$. The matrix $u(1)v(-1)u(1)$ interchanges the two weight spaces, so $1-b=0$. This proves the representation claim. All the basis changes can be made over the prime field by using the idempotents just obtained. Over the algebraic closure each projectivity lifts to $\mathrm{SL}_2$, proving the forward implication. The reverse follows by preservation of output equality. Equivalently the union of the mixed divisors is preserved, and the irreducible group $\mathrm{SL}_2$ cannot permute a finite collection of components nontrivially.

For a block of at least three sites, normalize the first three to $\infty,0,1$. An invariant output is an arbitrary rational function of the remaining normalized sites. An equivariant output is obtained by applying the inverse normalization to such a function, allowing a constant projective point. Thus all the freedom remaining in higher arities can be described in terms of cross-ratios. For fewer sites the representation is even more restrictive, since a projectivity fixing a generic pair has no other common fixed points.

## A consequence for ordinary image sets

The additional variables can give a rank law on **distinct outputs**, which need not have equal numbers of representations. Fix $0<\epsilon\le1$ and put $\eta=\min(\epsilon,1/2)/16$. Choose all input sets before the chart, each of size at least $p^\epsilon$. Allow the sets to coincide. Consider either of the following constructions.

* Use a common uniform projectivity and evaluate a rational function genuinely depending on two inputs on the left. On the right use another such function or a nonconstant rational function of a single input. One may also take two nonconstant single-input functions unless both are the same fractional-linear function.
* Use just a common uniform inversion and form a sum of $a\ge2$ transformed sets with nonzero coefficients on the left and a sum of $b\ge1$ on the right. Constant offsets on either side are allowed.

Degrees and numbers of inputs are bounded. Let $S,T$ be the sets of distinct finite outputs, dropping choices with a pole at any stage. Outside a fraction $O(p^{-\eta})$ of charts,
$$
  \sup_{\mathbb E_S u^2,\mathbb E_T v^2\le1}
      \left|\mathbb E_{s\in S,t\in T} u(s)v(t)\chi(s-t)\right|
                           \ll p^{-\eta}.                                \tag{5}
$$
In particular the inputs for $S$ and $T$ may be identical and so may the output rules when both have at least two inputs. Then (5) implies the [singular four-site law](paley-four-site-rank.md) with a power saving on the ordinary image set and on all its dense subsets. Indeed the fourth trace is at most the squared operator norm times the squared Frobenius norm. The result applies, for example, to the sumset of a typical inversion of **any** polynomial-size set. It does not assume small doubling of the starting set.

### Counting collisions uniformly in the starting sets

Write $M$ for the number of input tuples on one side. We claim that outside $O(p^{-\eta})$ of charts the corresponding image size satisfies
$$
                       |S|\gg p^{-\eta}\min(M,p).                        \tag{6}
$$
Retain only tuples whose entries are pairwise distinct within the tuple. At most an $O(p^{-\epsilon})$ fraction is lost. For the affine sum after inversion, every retained tuple gives a rational function of the pole with simple poles precisely at the input sites. Equality as rational functions restricts the second tuple to at most a permutation of the first. Otherwise the probability of collision is $O(1/p)$ by clearing denominators. Any particular retained tuple hits a pole with probability $O(1/p)$.

For a one-site or two-site function under a general projectivity, transitivity on distinct sites shows the same bound for excluded denominators. Suppose two ordered pairs of distinct sites have different underlying sets. If they share one site, three-transitivity and essential dependence on both variables rule out identical outputs as rational functions of the chart.

If the pairs are disjoint, normalize the first pair to $0,\infty$. The second becomes $z,\lambda z$ with $\lambda\ne0,1$. In every chart sending the first pair to a generic $x,y$, varying the remaining parameter lets $z$ run over the nonzero finite points before the final change sending $0,\infty$ to $x,y$. If the outputs were identical, the second output would always equal $F(x,y)$. Specialize to $z=0$ in the cleared equality. Both second inputs now equal $x$. Since the reduced numerator and denominator cannot both vanish identically along the diagonal, the projective value $F(x,x)$ is defined for generic $x$. This forces $F(x,y)=F(x,x)$, contrary to essential dependence on $y$. This argument is over the algebraic closure. Consequently, for disjoint pairs too, the cleared equality is a nonzero polynomial of bounded degree in the chart parameters. Again the collision probability is $O(1/p)$. For single inputs, transitivity on pairs and nonconstancy suffice.

The expected number of ordered collisions among retained, defined tuples is therefore $O(M+M^2/p)$ and the expected number of retained tuples lost to poles is $O(M/p)$. Markov's inequality and Cauchy–Schwarz give (6).

### Passing from tuples to the set

For the second side use $N$ and $T$ in (6). The tuple version of (1) applies to the difference of the two outputs, using the one-site and two-site results or the affine-form result with $a+b\ge3$. With the stated exceptional probability its normalized supremum is $O(p^{-2\eta})$.

If $M,N\le p$, choose a single preimage of every output and lift $u,v$ to those preimages, setting the other weights to zero. Multiplying the two lifted weights by $\sqrt{M/|S|},\sqrt{N/|T|}$ gives admissible tuple energies. The cost in the normalized estimate is $\sqrt{MN/(|S||T|)}\ll p^\eta$ by (6). This proves (5). If either $M$ or $N$ exceeds $p$, then $|S||T|\gg p^{1+\epsilon-2\eta}$. The complete Paley operator norm $\sqrt p$ gives (5) directly.

## Can a higher-arity formula transport products of old signs exactly?

There is also a chart-independent obstruction. It works for any fixed number of sites, including equivariant maps. Suppose the desired identity is
$$
       F(\mathbf X)-G(\mathbf Y)
       =U(\mathbf X)V(\mathbf Y)R(\mathbf X,\mathbf Y)^2
                      \prod_{(i,j)\in E}(X_i-Y_j)                       \tag{3}
$$
as rational functions, for nonzero $U,V,R$ and a set of pairs $E$. This allows arbitrary square factors and separate denominator signs. Every mixed factor of $AD-BC$ must be a cross difference by parity. By the essential-variable argument each such factor involves every essential site on both sides. Thus the functions each have just one essential variable and are the same fractional-linear function of their respective variables. The edge set must be that single pair. This excludes (3) for any genuine increase in the number of inputs.

There is a quantitative test for approximate identities on **full-field independent inputs**. Unless we are in the same one-pair case, the product of $P$ with the proposed edge factors has a mixed factor of odd multiplicity. Use the four-copy argument on this product with no chart, averaging instead in one of the variables of this factor. The other three copies cannot contain the same factor, and separability and the same discriminant exclusion apply. Mask factors at excluded denominators affect only $O(1/p)$ of the unweighted fourth trace. Thus even after arbitrary row and column sign choices the correlation with the proposed product is $O(p^{-1/8})$. This full-field assertion does not permit replacing the averaging coordinate by a sparse set.

### Independent charts on independent edges

There is a stronger test if the starting bias is tensorized. Draw $h$ independent pairs $(x_i,y_i)$, one site from each side of a prescribed rectangle, with all $2h$ choices independent. The signed mean of the product of the $h$ old entries is the product of the signed means. Apply an independent common projectivity $g_i$ to the endpoints of each pair. With homogeneous lifts the product sign changes only by a row sign, a column sign and a global sign, all absorbable into the weights. This remains true if some pairs were sampled from the same rectangle.

For fixed nonconstant rational outputs $F(\mathbf X),G(\mathbf Y)$, (1) now holds with the independent charts **unless** $F,G$ are the same fractional-linear function of $X_i,Y_i$ for some single matched index $i$. In fact the group $\mathrm{PGL}_2^h$ is transitive on the open set where $x_i\ne y_i$ for every $i$. Its only invariant irreducible divisors are therefore the matched diagonals. Each mixed factor of $AD-BC$ occurs once. If they are all invariant the essential-variable argument and the degree comparison force exactly the stated exception. Otherwise use (2) with independent chart parameters for the different pairs. All four copies use the same chart at a given index. The proof by a moving mixed factor requires just one parameter, and the other parameters are additional independent variables for the polynomial zero bound.

In particular the estimate applies to the mask $\prod_i\chi(x_i-y_i)$ itself. Even products of signs on extremely biased rectangles cannot be transferred uniformly across independent charts by any genuinely multi-input rational rule of bounded complexity. This argument is stronger than the check on the rational identity (3), since it also bounds approximate correlations on sparse inputs. Its chart quantifier matters. It gives no bound on an exceptional choice of charts or on a formula specifically fitted to those charts.

## A finite estimate for translated arrays

For an odd finite field of order $q$ take a table $L(x,y)$ in which no entry repeats within a row or within a column. Let $A,B$ be row and column sets of positive sizes $m,n$. Fix an arbitrary mask $|w(x,y)|\le1$ and let $t$ run over the field. With normalized energies of $u_t,v_t$ at most one,
$$
 \mathbb E_t\left|\mathbb E_{x\in A,y\in B} u_t(x)v_t(y)
             w(x,y)\chi(t-L(x,y))\right|^4
        \le \frac1m+\frac2n+\frac{14}{\sqrt q}.                       \tag{4}
$$
The weights may be chosen separately for every $t$. For distinct rows $x,z$ the pairs $(L(x,y),L(z,y))$ as $y$ varies are distinct and are never loops. Their weighted second moment over $t$ is at most $2qn+14\sqrt q\,n^2$ by the [projective pair estimate](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectiveMoment.lean). For identical rows use $qn^2$. Substitution into (2) gives (4). [Lean theorem with denominators cleared](../../../ArkLib/Research/ProximityGap/Frontier/PaleyTranslatedArrays.lean)

For $u,v,u+v$ all nonzero take $L(x,y)=(uy+vx)/(u+v)$. The identity
$$
        \frac u{x-t}+\frac v{y-t}
         =\frac{-(u+v)(t-L(x,y))}{(x-t)(y-t)}
$$
puts the two-term homogeneous case directly under (4), after absorbing the denominator signs into the weights and setting them to zero at the pole. The formula becomes unavailable exactly at the difference slope. The [higher-moment argument](paley-rational-families.md) gives an explicit pairing bound for these arrays and identifies the exceptional rational families of single-site maps even with just one random parameter.

## Why chart cancellation alone cannot finish the proof

The argument over projectivities works without change over fields of odd order $q$ of sufficiently large characteristic, with $q$ in place of $p$. In particular take $q=\ell^2$ for an odd prime $\ell$ and two disjoint subsets of the prime subfield. Every nonzero subfield element is a square since its order divides $\ell-1$, which divides $(q-1)/2$. Thus the original sign matrix consists entirely of ones. In every projective chart its entries are still a product of row and column signs using homogeneous brackets. At the same time all the typical-chart savings proved above for the moving factors hold, even for sets of size $q^\beta$ with any fixed $0<\beta<1/2$.

One may also impose the [fixed finite polynomial exclusions](paley-generic-restriction.md) before changing chart by taking $\beta$ small enough for the selection argument over the subfield. This example uses an actual field character. It shows why an argument from just these estimates and bounded algebraic exclusions still needs an ingredient that distinguishes prime fields. It is not a prime-field counterexample.

## Scope and checks

These results disprove a universal rational identity for transporting a bias to larger independent blocks. They do not exclude identities specific to the given sparse sets, maps of growing complexity or correlated choices on the two sides. The moving-factor test cannot control the original difference since its zero set is exactly the projective diagonal. The unrestricted conjecture remains open.

The [finite checks](../../../scripts/probes/probe_paley_rational_amplification.py) exercise the four-copy norm, the affine exceptions, an equivariant three-site map and the translated-array estimate (4). The geometric and polynomial arguments are written proofs.

~~~sh
python3 -B scripts/probes/probe_paley_rational_amplification.py
~~~
