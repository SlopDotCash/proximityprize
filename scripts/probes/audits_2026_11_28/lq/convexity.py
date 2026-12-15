# Check that increments of C(q,h) in q are nondecreasing (convexity used in the quotient cost bound)
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
def C(r, h):
    return (h+1)*r*(r+1)//2 - sum(max(0, 2*l+1-r)*max(0, l+h+1-r) for l in range(r))
bad = []
for h in list(range(0, 60)) + [300, 400, 500, 1300, 2500]:
    prev = None
    for q in range(1, 3*h + 60):
        inc = C(q, h) - C(q-1, h)
        if prev is not None and inc < prev:
            bad.append((h, q, prev, inc)); break
        prev = inc
print("violations:", bad[:10])
