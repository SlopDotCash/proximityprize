# A fixed parity profile with nearly all simple critical sites gives at most three partitions

Let \(m=268435454\) at the [first-prime quarter-rate successor](quarter-successor-split-pencil.md).
Fix the unlabelled union \(S\) of size \(N=3m\) and the set of
source sites of even local degree. If that set has size at least
\(2m-4\), then **at most three unordered partitions** of \(S\)
can be the complete fibers of a pencil with these data. In
particular this holds for simple critical points, even when
some critical values coincide. No monodromy assumption is needed.
The even-degree sites need not be rational. This result does
not bound the number of possible profiles.

Use the [Cauchy test](quarter-cauchy-ramification.md) and
[critical-value curve](quarter-cauchy-lines.md). Put
\(r=\lceil\deg B/2\rceil\), so the prescribed set has size
\(2r\), including infinity when necessary. Here \(m-2\le r\le m-1\).
The kernel including the moment equations has dimension at most
two because \(3(3+r)>3m\). It suffices to study a projective
line with a putative collection of four successful parameters.
Each vector gives just one partition as in the cited proof.

Retain its notation. The original source maps by \(U\) of degree
\(e\) to the quotient line. On the latter, \(h=N/e\),
\(a=d/e\), \(h/2<a<h\), and the descended functions have the
\(h\) simple poles \(\Pi\) in common for successful parameters.
Use \(z,t\) on this line and the notation \(z_X=z\circ U\)
of degree \(d\) upstairs. Take the parameter infinity outside
the four parameters and the branch values of \(z_X\), and
outside the images of \(S\) by \(z_X\). This is possible
since changing the line coordinate changes \(z_X=-f_0/f_1\)
by the same projectivity. The parameter infinity then has a
vector nonzero on every site.

## How many moving zeros are forced

Upstairs the ramification divisor of a successful \(G_u\) is
\[
          E+2J+2z_X^*(u),\qquad \deg J=g=N-1-r-d,
\]
where \(E\) is the reduced divisor of the \(2r\) even-degree
sites and \(J\) is effective and fixed. Indeed homogenize
the numerators of \(f_i\) over the locator to degree \(N-1-r\)
and take their gcd divisor \(J\). The numerator of \(f_0+u f_1\)
then has divisor \(J+z_X^*(u)\). The displayed formula follows
from \(G_u'=B(f_0+u f_1)^2\), including infinity by degree
since all finite multiplicities have been accounted for.

Over the two special targets a local degree \(3l\) contributes
\(2l+(l-1)\) to ramification. Thus the total there is at
least \(4m\) **plus** the number of sites of \(E\) there,
because each such site has even \(l\). This pays for all
contributions from \(E\). Consequently at least
\[
                 2m-g=d+r-m+1\ge d-1
\]
of the degree of \(z_X^*(u)\) lies over the special targets.
These points form a pullback, regardless of whether the two
fibers remain cube fibers after descent. On the quotient line
their total multiplicity in \(z^*(u)\) is therefore at least
\(a\) when \(e>1\), and at least \(a-1\) when \(e=1\).

## The extra cost at a ramification point of the parameter

As in the critical-value proof the available arithmetic genus of
the image of \((z,t)\) after the two blowups at infinity is
\((a-1)^2\). At finite parameters, each special fiber with moving
multiplicity \(R\) uses at least \(\binom R2\) of this budget.
Call these the charged points on the image.

Every point \(w\in\Pi\) has local degree \(j\ge2\) for \(z\),
since its preimages in \(S\) are unramified for \(U\) and
ramified for \(z_X\) by the Cauchy condition. The parameter
\(u_0=z(w)\) is finite and unsuccessful, since the corresponding
vector entry vanishes. The branch at \(w\) has multiplicity
\(j\) in the image. Indeed \(G_{u_0}\) is regular there with
derivative \((z-u_0)^2 H_2'\) of order at least \(2j-2\).
Also \(H_1+u_0H_2\) is regular by cancellation of its simple
pole, seen on the original line from the residues. In
\[
 t=G_{u_0}+2(z-u_0)(H_1+u_0H_2)+(z-u_0)^2H_2
\]
all changes from the value at \(w\) thus have order at least
\(j\). This costs at least \(\binom j2\ge j-1\) **in addition**
to the charged points. As always the sum of the individual costs
is a lower bound if several branches meet at the same point.

If \(e>1\), four parameters already require at least
\(a(a-2)\) at the charged points by distributing \(a\) between
two points as equally as possible. Adding at least \(h>1\)
from \(\Pi\) exceeds \((a-1)^2\). It remains to handle \(e=1\).

Let \(w\notin\Pi\) have local degree \(j\ge2\) for \(z\),
and put \(u_0=z(w)\). Use the regular local surface coordinates
\[
        z-u_0,\quad t-G_z(w),
\]
where \(G_z(w)=H_0(w)+2zH_1(w)+z^2 H_2(w)\).
The orders on this branch are \(j\) and at least \(2j+c+1\),
where \(c=\operatorname{ord}_w dH_2\ge0\).
Indeed the derivatives of \(G_{u_0},H_1+u_0H_2,H_2\)
have orders \(2j+c,j+c,c\), respectively. The expansion above
gives the claim after subtracting the quadratic evaluated at
\(w\). The integrations are valid in the stated characteristic,
as the rational functions on this line have degree at most \(h\)
and the nonzero derivative orders come from ordinary local degrees.

After blowing up once, the branch still has multiplicity \(j\).
This gives at least \(\binom j2\ge j-1\) extra, strict if
\(j\ge3\), even if the original image point was charged.
If the original point was uncharged, the first blowup is also
extra and strictness follows. If \(j=2\) and it was charged,
the local degree of \(G_{u_0}\) at \(w\) is \(5+c\) and
divisible by three since \(e=1\). Thus \(c\ge1\). After two
blowups the orders are still two and at least two, so a third
blowup pays at least one more. Hence every ramified point away
from \(\Pi\) gives strictly more than \(j-1\) extra.

Summed over the ramification divisor of \(z\), the extra cost
is at least \(2a-2\). The four parameters would require at least
\((a-1)(a-3)\) at their charged points. These bounds sum to
exactly \((a-1)^2\), so all inequalities must be equalities.
In particular every ramification site belongs to \(\Pi\), all
with index two, giving \(2a-2=h=N=805306362\).
Then \(a=402653182\) is even. Distributing the odd total
\(a-1\) between two integer multiplicities costs strictly more
than \((a-1)(a-3)/4\) per parameter. This last contradiction
proves the assertion.
