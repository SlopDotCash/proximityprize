"""Compare plcheck failure histograms with the random-value model behind the PL conjecture.

plcheck prints, for each support size m, the number h[c] of (A canonical, B, class, value) with
exactly c points of the class (outside A u B) where Z_A/Z_B takes that value, restricted to pairs
that are not antipodally symmetric on the other class.  In the random-value model the values of
the ratio at the r ~ (n - 2m)/2 points of a class are independent and uniform in F_p^*, so the
expected number of values of multiplicity exactly c, per pair and class, is
    (p-1) * C(r, c) * (p-1)^{-c} * (1 - 1/(p-1))^{r-c}.
(The antipodality filter removes a negligible fraction of pairs; r = (n-2m)/2 ignores the
imbalance of the two classes, which matters only at n = 16.  Values of multiplicity above m are
impossible, since Z_A - v Z_B has degree at most m.)  The script prints observed and
predicted counts for c >= 3 and the ratio.  Usage: python3 pl_heuristic.py pl_<n>_<p>.txt ...
Also prints the production numbers of section 5.2 of the note.
"""
import math
import re
import sys


def predicted(n, p, m, canonA, c):
    pairs = canonA * math.comb(n - m, m)
    r = (n - 2 * m) // 2
    q = p - 1
    # a ratio of two degree-m locators takes a value at most m times (degree cap)
    per = q * math.comb(r, c) * q ** (-c) * (1 - 1 / q) ** (r - c) if c <= min(r, m) else 0.0
    return 2 * pairs * per


def main():
    # Refuse a run that compares nothing: no file printed only the
    # production numbers, exit 0; a missing file tracebacked in
    # open(); and a file without n=/p= or histogram lines
    # tracebacked on a None regex match / missing "hist PL:" field.
    if len(sys.argv) < 2:
        sys.exit("usage: pl_heuristic.py pl_<n>_<p>.txt [...]")
    for f in sys.argv[1:]:
        try:
            with open(f, encoding="utf-8") as source:
                txt = source.read()
        except (OSError, UnicodeError) as error:
            sys.exit(f"cannot read {f}: {error}")
        _n = re.search(r"n=(\d+)", txt)
        _p = re.search(r"p=(\d+)", txt)
        if _n is None or _p is None:
            sys.exit(f"{f}: no n=/p= header to compare against the model")
        n = int(_n.group(1))
        p = int(_p.group(1))
        if not any(re.match(r"m=(\d+) canonA=(\d+) PLmax=(\d+)", line)
                   for line in txt.splitlines()):
            sys.exit(f"{f}: no histogram lines to compare against the model")
        for line in txt.splitlines():
            mm = re.match(r"m=(\d+) canonA=(\d+) PLmax=(\d+)", line)
            if not mm:
                continue
            m, canonA = int(mm.group(1)), int(mm.group(2))
            if "hist PL:" not in line:
                sys.exit(f"{f}: histogram line without a 'hist PL:' field: {line!r}")
            if not all(x.isascii() and x.isdigit() for x in line.split("hist PL:")[1].split("|")[0].split()):
                sys.exit(f"{f}: malformed histogram counts: {line!r}")
            try:
                hist = [int(x) for x in line.split("hist PL:")[1].split("|")[0].split()]
            except ValueError:
                sys.exit(f"{f}: malformed histogram counts: {line!r}")
            rows = []
            for c in range(3, max(len(hist), 3) + 2):
                obs = hist[c - 1] if c - 1 < len(hist) else 0
                pre = predicted(n, p, m, canonA, c)
                if pre < 1e-3 and obs == 0:
                    continue
                rows.append("c=%d obs %d pred %.3g" % (c, obs, pre))
            if rows:
                print("n=%d p=%d m=%d: %s" % (n, p, m, "; ".join(rows)))
    # production numbers (section 5.2)
    lp = 158.0
    for nu in (30, 29):
        n = 2 ** nu
        s_one = 2.085 * n / lp + 1
        k_two = (2.585 * n / lp + 1) / 2
        print("level 2^%d: one-class counting threshold s* = %.4g, two-class k* = %.4g, pigeonhole s <= %d"
              % (nu, s_one, k_two, int((1.5 * n / 4 - math.log2(n / 4 + 1)) / lp) + 1))
    for (nu, s, k) in ((30, 178956971, 89478484), (29, 89478486, 44739242)):
        n = 2 ** nu
        print("level 2^%d: log2 E[PL(%d) counterexamples] <= %.4g, log2 E[PL*(%d)] <= %.4g, ratios %.2f / %.2f"
              % (nu, s, n * (math.log2(3) + 0.5) - (s - 1) * lp, k, n * (math.log2(3) + 1) - (2 * k - 1) * lp,
                 s / (2.085 * n / lp + 1), k / ((2.585 * n / lp + 1) / 2)))


if __name__ == "__main__":
    main()
