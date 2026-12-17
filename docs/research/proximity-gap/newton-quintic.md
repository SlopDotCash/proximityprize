# The limiting Newton partition from two faces

The narrowest margin in the [seven-degree comparison](newton-prices-half.md)
occurs at length three and the partition $(3,3,3,3,3)$. This case
uses the whole available ordinate degree fifteen, so no degree-one
group can have been removed. The coefficient is $B=c(X)F(X,Y)^3$,
where $F$ is primitive of ordinate degree five and squarefree over
the function field. The [local argument](../../../ArkLib/Research/ProximityGap/Frontier/NewtonQuintic.lean)
only needs the two extreme faces and a strict second-moment
inequality, with no list of quintic polygons.

At any mark use the [finite Newton sequence](newton-sylvester.md)
$x_i$ for $F$ at denominator $60$. Let $h$ be the order of $c$,
$s=x_0$ the specialized multiplicity, and $b$ the ordinary order
of the translated quintic. The exact step identities telescope to
$$
  \sum_{i=0}^{59} x_i = 60 b,\qquad
  b=\operatorname{ord}_a A_{x_{59}}+x_{59}.
$$
Here $A_j$ denotes the coefficient of ordinate power $j$ after
translating by the received value. In particular $0\le b\le s\le5$.
Let $z$ be the local order of the derivative resultant after
dividing out the leading coefficient. The diagonal estimate gives
$60z\ge\sum_i x_i(x_i-1)$. Since $z$ is an integer and the
squared deviations from $b$ sum to at least one when $x_0>b$,
$$
 z\ge b(b-1)+\mathbf1_{b<s}.
$$
Both inequalities hold at leading-coefficient zeros.

The first face has parameter order zero by primitivity. Cubing
the exposed term, adding the content, and using $L_3(u)=(3-u)_+$
gives $g\le3s+2h$. The last face gives $g\le3b+h+3$ by dropping
the nonnegative loss. This proves the two required ceilings on
the original equation's forward contact.

The [moment proof](../../../ArkLib/Research/ProximityGap/Frontier/NewtonQuinticMoment.lean)
uses $M=10^8$ and checks, for all hit probabilities $p\in[0,1]$,
$$
 Mpg\le548267834-1269633517p+1944922511p^2+33672722z+Mh .
$$
For $h\le3$, substitute the lesser contact ceiling and the lower
bound on $z$. The discriminant of the resulting quadratic in $p$
is nonpositive for every $b\le s\le5$. Above three the ceiling
increases by one per content order, paid by $M(1-p)$.

At $D=536870911$, write $E$ for the excess of $F$ above $5D$.
The global order budget of the divided resultant is $20D+8E$,
and the sum of the content orders is at most $\deg c$. If
$\sum p_a=723167700$ and
$$
 \sum p_a g_a\ge17D+723167700-4-22000000+\deg c+3E,
$$
then summing the local inequalities gives
$\sum p_a^2>0.455\cdot1073741824$. Here $8\cdot33672722<3M$,
so the proof does not require an upper bound on $E$.

This covers one partition for actual polynomial input under the
stated factorization, degree, primitivity, nonzero resultant,
contact and tightness hypotheses. The other partitions and the
global interpolation and population comparisons remain separate.
