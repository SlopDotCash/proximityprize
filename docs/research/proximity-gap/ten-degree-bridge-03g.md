# Complete index-ten linear removal at 213500000 agreements

At n=2^30, k=2^26 and A=213500000,
the entire regular **index-ten, last-degree-one** component with
height at most 1350 and jet degree at most 42 admits a proper auxiliary
for every weighted degree delta>=8D, D=k-1. The new finite degree
bridge fits inside the existing Ten auxiliary envelope. Its regular
label price therefore needs no additional section charge.

This extends the index-ten part of the [earlier calculation](sixteenth-combined-endgame.md).
Other removal comparisons and all preceding charges remain necessary.
In particular, an exact replay of the inherited signed windows at
213500000 fails its index-eight, combined-degree-four, degree-seven
coverage test.

## A finite bridge using actual support classes

Let f be primitive irreducible, regular on its strictly assigned
witnesses, with actual caps (h,d,10,1,z). The support inequalities

    10<=2d+1, 10<=d+z, 2z<=11

imply d>=5 and max(2,10-d)<=z<=5. If delta<=13D then d<=13.
There are exactly thirty such (d,z) classes. Work over the production
prime fields, on arbitrary injective grids, retaining every original
full nonjoint support as in [linear combined sections](linear-combined-sections.md).

Use the source

    (H,V,W,L,U)=(2000000000,169193,52411,17000,27850),
    q0=60320.

The slope is 1815 at

    (6,4),(7,3),(8,2),(8,3),(9,2),(9,3),
    (10,2),(11,2),(12,2),(13,2),

and 1715 at the other twenty classes. Set q_g=max(0,q0-i g).
With the exact source and shifted dimensions N,J,N',J', E=N-N',
and the original specified local-image difference K(g), verify

    E[q0 A-i(delta+eta(delta))]+N' delta-D(J-J')-nK(g)>0,
    eta(delta)=min(A-D,(delta-4D)/3),                      (1)

through the first zero contact tail, at h=d,1350 and on

    max(d,10)D <= delta <= 13D.

The degree dependence is affine on each side of delta_b=D+3A.
Check both interval endpoints and that bend when inside the interval.
The affine height chamber holds because H-1350>=max(V,q0+W).
These endpoint tests are sufficient for all actual heights and degrees.
The signed determinant gives a proper nonmultiple of the single factor.

There are 5,372 complete contact/height/degree comparisons. The least
normalized margin, after division by (q0-i)E, is exactly

    7885333063314570879982714006455422
    /13715185713145877695260629835 > 574934.

## The two lower intervals and the whole upper tail

Keep the established Ten source shape

    m=192000, H=8000000000, W=221488, L=55168, U=109344,
    V=floor((mA-1)/D)=610827.

Use ordinary strip corners (h,d,w,last) lower bounded by (4,4,10,1),
with the three degree/excess pairs

    (8D,5D/3), (9D,2D), (13D,A-D).

The first covers through 9D+2, the second through 10D+2, and the
third covers the entire admissible tail from 13D. Their exact normalized
surplus floors are respectively 814696, 216601 and 33216.
The bridge (1) fills the interval from 10D through 13D. A factor with
d>13 has delta>=dD and uses the upper tail directly. All integer
endpoints overlap, including the impossible d=4 bookkeeping corner.
The theorem is restricted to actual last degree one throughout.

Every one of the bridge's five caps is at most the corresponding
ordinary source cap. Thus all auxiliaries, whichever comparison
produces them, fit a common envelope. Apply the retained-cap
[one-section price](retained-multisections-03f.md) with factor upper
triple (1350,42,10), terminal body (1349,41,8), auxiliary triple
(8000000000,610827,221488), and retained last cap 55168. The regular
fee for the component is

    27209327397594990556747890596437412784.

Only one proper section is used on a particular factor. The finite
bridge and the ordinary alternatives are not summed as independent
sections. There is no new singular exception or assumed transverse
intersection. The original nonjoint persistence and characteristic
conditions are checked under the same production hypotheses.

## Reproduction

    python3 -B scripts/probes/probe_ten_degree_bridge_03g.py
    python3 -O -B scripts/probes/probe_ten_degree_bridge_03g.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TenDegreeBridge03g.lean

The small checker imports the existing exact lattice kernel and
retained-cap price routine. It recomputes both populations, every
bridge contact, all three ordinary division debits, actual support
exhaustion, interval overlaps, common caps and the fee. It contains no
saved search ranks or floating arithmetic. There are 146 admissible
support-degree cases through d=42, of which thirty use the bridge.

Lean proves the support and degree bounds, affine interval reduction,
the two adaptive degree charts, interval joining and the common source
envelope. Its seven printed axiom sets are standard. The polynomial
rank, determinant and terminal geometry remain written inputs.
