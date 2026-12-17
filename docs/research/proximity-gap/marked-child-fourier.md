# Choosing the product and both signs still falls short of eight sites

This is a written obstruction for the **marked-child, uniform-seven**
family of [the marked-child calculation](marked-child-anchor.md).
Allow an adversary to choose the most favorable product and positive
sign, then to select up to 524288 individual signed patterns at the
negative anchor. No such choice has more than
**338922059049562385421147451708084756483** masks. This is already
less than the largest budget `2^128-1`, even before label collisions.

Here a signed pattern means a sibling-difference pattern together
with one of the two negative-anchor signs. The result counts those
as distinct slots. It does not preclude coincidences of negative-anchor
values between different patterns in a particular field, changing the
original path sums, or a different witness construction.

## A joint group of 512 buckets

For an admissible mask T of 130 exponents in 1 through 255 define

    b(T) = (sum of the selected exponents)/2 mod 256,
    e(T) = number of selected exponents above 128 mod 2.

The sum is even because the 64 original path sums total 448, every
internal node contributes an even number of times, and exactly the
leaf exponents are odd. Put ζ = exp(2πi/256). The identity

    1 − ζ^j = −2i exp(πij/256) sin(πj/256)

shows that `L_T(1) = A ζ^b(T)` with A independent of T. Indeed,
the sines are positive and the product of their squared magnitudes,
after multiplying by 4 per root, is the uniform norm product. Also
`L_T(0) = ζ^(2b(T))`. For a fixed difference pattern σ the translated
path sums are fixed, so the analogous identity

    −1 − ζ^j = −2 exp(πij/256) cos(πj/256)

gives `L_T(-1) = A_σ ζ^b(T) (-1)^e(T)`, with A_σ independent of the
choice of mask having that pattern. The sign of the cosine is exactly
the test j > 128. These identities transfer to every finite field
containing a primitive 256th root. To see this, express A and A_σ
using one witness times the inverse root of unity and sign, so the
identities lie in the integral cyclotomic ring. Reducing along the
homomorphism taking ζ to the chosen order-256 element is valid since
it satisfies `X^128+1=0`. The anchor products remain nonzero, so fixing
the positive-anchor value fixes b and automatically fixes the product.

## Absolute discrepancy over all patterns

Let `N_σ(b,e)` count masks in a given bucket and let `M_σ` be the
total over b,e. For the unnormalized Fourier transform on
`Z/256 × Z/2`, Fourier inversion gives

    512 N_σ(b,e) ≤ M_σ + sum over nontrivial (k,t) of |N̂_σ(k,t)|.

We bound the sum of the second terms over **all** patterns, regardless
of which particular signed patterns will later be chosen.

Fix all pair occupancies. At a singly occupied pair `{j,256-j}` with
`1 ≤ j ≤ 127`, switching its orientation increments b by `128-j`
and toggles e. Thus the magnitude of its two terms in the character
sum is

    2 |cos(π (k(128-j)+128t)/256)|.

The contributions multiply since the orientation choices are
independent and their increments add. At the marked node j = 32
only one orientation is available. Empty and doubly occupied nodes
also have weight one. The occupancy fixes the pattern, so after
applying the triangle inequality within each pattern we may sum the
nonnegative weights over all occupancy vectors once.

For an angle `x` let `r = dist(x,ℤ)`. On `0 ≤ r ≤ 1/2`,
concavity gives `sin(πr/2) ≥ √2 r` by the chord between the endpoints.
Hence `|cos(πx)| = 1−2 sin²(πr/2) ≤ 1−4r²`. Apply this to the rational
angle inside the cosine above. All weights have denominator dividing
`128²`. To bound the sum, drop the size-130 restriction after taking
absolute values, but still require each path sum to be seven.
At a node j with required remaining height h, sum the weight for each
allowed occupancy x times the child values at h−x. At a leaf take only
occupancy h. This recurrence with a common denominator `(128²)^127`
bounds all 511 nontrivial frequencies combined by

    E = 10533915801874421194596239606136846.

The [integer verifier](../../../scripts/probes/probe_marked_child_fourier.py) uses no
trigonometric evaluations. Run `python3 scripts/probes/probe_marked_child_fourier.py`.

## The best possible choice under this accounting

For fixed b, repeat each pattern score twice, once per e. The sum of
the 524288 largest entries of this repeated list is twice the mass
of the 262144 largest patterns. The [all-cost calculation](../../../scripts/probes/probe_half_marked_child.py)
with `--all-costs` gives that mass as

    M = 86764036582772168793392553041030091522908.

Even if both signs of every pattern were chosen, its Fourier error
would appear at most twice. Therefore the sum of selected counts for
the best b and best 524288 signed patterns is bounded by

    floor((2M + 2E)/512) = 338922059049562385421147451708084756483.

The deficit in the 256-bucket scale, `256(2^128-1)-M`, exceeds E
by a factor above 33000. Nonuniformity of the product and sign
classes cannot bridge the gap for this family.
