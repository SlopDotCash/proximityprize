# An odd block size at half rate

At length $2^{30}$ and dimension $2^{29}$ the full sponsor range
$q<2^{256}$ allows a second anchor to contribute one agreement.
The resulting error ceiling is **524,288,000** for every positive
interleaving width on every smooth domain. This saves one error
over the full-range [single anchor](../../../ArkLib/Research/ProximityGap/Frontier/AnchoredHalfRateSponsorList.lean).
For $q<2^{255}$ the existing [two-anchor construction](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeCeilings.lean)
gives 524,287,992. The cost-four shell below improves this to **524,287,991**. The written [pole construction](pole-palette.md)
has a stronger full-range bound and requires a different population calculation.

## Why the extra agreement fits

Take the [eighteen existing blocks](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeCeilingsFamily.lean)
on the quotient of order 256. Each block has 272 states. Use total block size
129 and total cost at most five, with the existing cost of each sibling pair
capped at five. The count of assignments is

$$
92\,537\,313\,750\,055\,953\,681\,705\,839\,107\,700\,284\,194\,816.
$$

Each assignment gives a set of 130 exponents including the fixed exponent
192. Use the exponent sum of this larger set modulo 512 as the label.
All sums are even, so a largest class has at least
$361473881836156069069163434014454235136$ members, more than $2^{128}$.
Remove 192 from each set. This is injective since reinserting 192 recovers
the original set. The locator values at zero and one remain constant within
the class because removal divides each value by a fixed nonzero scalar.

At the quotient point $-1$ the locator values before removal are determined
by the label, a sign and a vector of nine triples. There are 1,744,525 vectors
of cost at most five, including vectors that need not occur in the family.
The removed factor is again nonzero. This gives at most 3,489,050 values
after removal, fitting in one fibre of size $h=2^{22}$.

The two-anchor lift gives $129h$ agreements on the selected fibres, $h$ at
one, $h-1$ common roots over exponent 64, and one agreement at $-1$.
The total is $131h$, leaving $125h$ possible errors.

## Restricting to a shell

For the smaller budget $q<2^{255}$, keep the fixed exponent 192 and use
total block size 128. Discard every assignment whose cost is below four
or above four. Exactly
$46625026261015828785399382186198195765248$ assignments remain.
This exceeds $256\cdot 2^{127}$. There are exactly 203,706 vectors of cost
four. Allowing two signs gives 407,412 values, so ten sites per value fit
in $2^{22}$ sites. This gives $131h+9$ agreements.

More generally, when $n=512m$ with $m>0$, write $h=2m$.
For each of these constructions the first failure is at most
$125h+1-\lfloor h/K\rfloor$ where $K$ is the palette bound. Use the
smallest applicable $K$ by checking whether the population exceeds
$256\lfloor q/2^{128}\rfloor$. The intermediate choice $K=450074$
from the existing cost-at-most-four family covers some fields above
$2^{255}$.

## Lean entry points

In [SponsorListLift.lean](../../../ArkLib/Research/ProximityGap/Frontier/SponsorListLift.lean),
`card_selected` and `card_vectors` evaluate the two counts by extracting
digits of powers. `prize_failure` states the strict list-size inequality and
`first_failure_le` bounds the operational first failure. The shell uses
`shell_prize_failure` and `shell_first_failure_le`. The three choices
are combined in `first_failure_multiple`. No equality of the
first failure with this ceiling follows.
