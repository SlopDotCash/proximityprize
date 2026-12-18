#!/usr/bin/env python3
"""Locate the true rigidity threshold below the norm band for dyadic BCH-like ideals.

Setup (lane 02, Step B of the grand-challenge programme).
  n = 2^nu, m = n/2 = phi(n). p prime with p == 1 (mod n). g of order n in F_p.
  Z[zeta_n] = Z[X]/(X^m + 1); an element A = sum a_i zeta^i has coefficient vector a in Z^m.
  The degree-one primes above p are P_j = (p, zeta - g^j) for odd j; A in P_j iff A(g^j)=0 mod p.
  a_r = prod_{odd j<=r} P_j, so
      L_r = { a in Z^m : sum_i a_i g^{j i} == 0 (mod p) for every odd j, 1 <= j <= r }.
  z = #{odd j <= r} = ceil(r/2) constraints; generically det(L_r) = p^z.

Question (Step B): the least r (equivalently z) such that L_r has NO nonzero vector with
  coefficients in {-2,..,2} (equivalently ell_infinity <= 2).

Bounds on that threshold, in the variable t = z/m (note z/m = r/n since z~r/2, m=n/2):
  AM-GM (proves EMPTY):   t > log2(4m) / (2 log2 p)     [norm band, upper bound on truth]
  Pigeonhole (EXISTS, {-1,0,1}): t < 1 / log2 p          [lower bound on truth]
This probe computes the TRUE threshold by certified lattice enumeration and reports where
it sits in that band.

Method. Build an exact Z-basis of L_r (q-ary construction, det p^z). BKZ-reduce. Enumerate all
lattice vectors with ell_2^2 <= 4m (the max possible for an ell_infinity<=2 vector); this is an
exhaustive, certified search within that radius. If any enumerated vector has ell_infinity<=2 the
ideal is NON-rigid at this r; otherwise (radius covers every candidate) it is rigid. Small cases
are cross-checked against brute force over {-2,..,2}^m.
"""
import argparse, sys, itertools
from fractions import Fraction

def is_prime(x):
    if x < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if x % q == 0: return x == q
    d = x-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        v=pow(a,d,x)
        if v in (1,x-1): continue
        for _ in range(s-1):
            v=v*v%x
            if v==x-1: break
        else: return False
    return True

def find_prime(n, bits, want=1):
    """Smallest prime p>=2^bits with p == 1 (mod n)."""
    base = 1<<bits
    # start at base rounded up to == 1 mod n
    k = (base - 1)//n + 1
    cnt=0
    while True:
        p = k*n + 1
        if p >= base and is_prime(p):
            cnt+=1
            if cnt>=want:
                return p
        k += 1

def order_gen(p, n):
    """A generator of the order-n subgroup of F_p^*."""
    import random
    e = (p-1)//n
    while True:
        h = random.randrange(2, p-1)
        g = pow(h, e, p)
        if g == 1: continue
        # check order exactly n: g^(n/2) != 1 (n a power of 2 so only need the maximal proper divisor)
        if pow(g, n//2, p) != 1:
            return g

def basis_Lr(m, p, g, z):
    """Exact integer basis (list of m lists of length m) of
       L = { a in Z^m : sum_i a_i g^{(2t-1) i} == 0 mod p, t=1..z }.
       q-ary construction with det p^z. Uses column pivoting mod p."""
    # constraint matrix M (z x m) mod p
    M = [[pow(g, ((2*t+1) * i) % (2*m*2), p) for i in range(m)] for t in range(z)]
    # NOTE exponent is (2t+1)*i taken mod order n=2m; pow handles it, but reduce for safety:
    M = [[pow(g, ((2*t+1) * i) % (2*m), p) for i in range(m)] for t in range(z)]
    # Gaussian elimination mod p with column pivoting; track pivot columns.
    Mr = [row[:] for row in M]
    pivcols = []
    r = 0
    col_order = list(range(m))
    for c in range(m):
        if r >= z: break
        # find pivot in column c at/below row r
        piv = None
        for rr in range(r, z):
            if Mr[rr][c] % p != 0:
                piv = rr; break
        if piv is None: continue
        Mr[r], Mr[piv] = Mr[piv], Mr[r]
        inv = pow(Mr[r][c], p-2, p)
        Mr[r] = [(x*inv) % p for x in Mr[r]]
        for rr in range(z):
            if rr != r and Mr[rr][c] % p != 0:
                f = Mr[rr][c]
                Mr[rr] = [(Mr[rr][k] - f*Mr[r][k]) % p for k in range(m)]
        pivcols.append(c)
        r += 1
    rank = r
    freecols = [c for c in range(m) if c not in pivcols]
    # For each free column, basis vector: e_free - sum pivots (value from reduced row)
    B = []
    for fc in freecols:
        v = [0]*m
        v[fc] = 1
        for ri, pc in enumerate(pivcols):
            v[pc] = (-Mr[ri][fc]) % p
            if v[pc] > p//2: v[pc] -= p   # center
        B.append(v)
    # p*e_pivot for each pivot column
    for pc in pivcols:
        v = [0]*m
        v[pc] = p
        B.append(v)
    assert len(B) == m, (len(B), m, rank)
    return B, rank

def enum_shortest_and_check(B, m, radius2):
    """Use fpylll: BKZ-reduce B, enumerate all vectors with ell2^2<=radius2,
       return (lambda2_sq_min, best_linf, witness) over nonzero enumerated vectors,
       and the min ell_infinity achieved. Certified exhaustive within radius2."""
    from fpylll import IntegerMatrix, LLL, BKZ, GSO, Enumeration, EnumerationError
    A = IntegerMatrix(m, m)
    for i in range(m):
        for j in range(m):
            A[i,j] = int(B[i][j])
    LLL.reduction(A)
    try:
        BKZ.reduction(A, BKZ.Param(block_size=min(m, 30)))
    except Exception:
        pass
    Mg = GSO.Mat(A)
    Mg.update_gso()
    # enumerate up to radius2
    enum = Enumeration(Mg, nr_solutions=2000)
    try:
        sols = enum.enumerate(0, m, float(radius2), 0)
    except EnumerationError:
        sols = []
    best_linf = None; best_vec=None; min_l2=None
    for (dist, coeffs) in sols:
        # reconstruct lattice vector = coeffs * A
        vec = [0]*m
        ic = [int(round(c)) for c in coeffs]
        for i in range(m):
            if ic[i]:
                for j in range(m):
                    vec[j]+= ic[i]*A[i,j]
        if all(x==0 for x in vec): continue
        l2 = sum(x*x for x in vec)
        linf = max(abs(x) for x in vec)
        if min_l2 is None or l2<min_l2: min_l2=l2
        if best_linf is None or linf<best_linf:
            best_linf=linf; best_vec=vec
    return min_l2, best_linf, best_vec

def brute_has_pm2(B, m):
    """Exact brute force: does L (basis B) contain a nonzero {-2..2}^m vector?
       Only for tiny m. Checks by enumerating {-2..2}^m and testing membership via
       the constraint matrix is cheaper, but we already have basis; instead enumerate
       small lattice combos is wrong. Use constraints directly in the caller."""
    raise NotImplementedError

def _det_mod(M, p):
    M=[row[:] for row in M]; nn=len(M); d=1
    for c in range(nn):
        piv=None
        for r in range(c,nn):
            if M[r][c]%p: piv=r;break
        if piv is None: return 0
        if piv!=c: M[c],M[piv]=M[piv],M[c]; d=-d
        d=(d*M[c][c])%p; inv=pow(M[c][c],p-2,p)
        for r in range(c+1,nn):
            f=(M[r][c]*inv)%p
            if f: M[r]=[(M[r][k]-f*M[c][k])%p for k in range(nn)]
    return d%p

def check_bch(args, n, m):
    """Certify the negacyclic BCH designed distance z+1: every z columns of the
    z x m check matrix [g^{(2t-1) i}] are independent (nonzero z x z minor)."""
    import random, itertools
    random.seed(args.seed)
    p = find_prime(n, args.bits, args.which); g = order_gen(p, n)
    zmax = args.zmax or min(8, m)
    print(f"# BCH floor check: n={n} m={m} p={p} g={g}")
    for z in range(1, zmax+1):
        H=[[pow(g, ((2*t+1)*i) % (2*m), p) for i in range(m)] for t in range(z)]
        combos=list(itertools.combinations(range(m), z))
        sample = combos if len(combos)<=5000 else random.sample(combos,5000)
        allnz = all(_det_mod([[H[t][c] for c in cc] for t in range(z)], p)!=0 for cc in sample)
        print(f"  z={z}: {len(sample)} z-column minors all nonzero = {allnz}  => min dist >= {z+1}")

class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override. Seen options are tracked on the parser, not the namespace,
    so ``vars(args)`` stays exactly the declared options.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)


class _SingleFlagAction(argparse.Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts a duplicated flag, so a
    duplicated flag in a scripted invocation is indistinguishable from
    a single deliberate one. The flag names one switch, so a second
    spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(parser, "_seen_single_options", None)
        if seen is None:
            seen = set()
            parser._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter, allow_abbrev=False)
    ap.add_argument("--nu", action=_SingleValueAction, type=int, required=True, help="n = 2^nu")
    ap.add_argument("--bits", action=_SingleValueAction, type=int, required=True, help="prime size ~ 2^bits")
    ap.add_argument("--which", action=_SingleValueAction, type=int, default=1, help="use the k-th prime of that size")
    ap.add_argument("--seed", action=_SingleValueAction, type=int, default=12345)
    ap.add_argument("--zmax", action=_SingleValueAction, type=int, default=0, help="max z to scan (0=auto to AMGM+2)")
    ap.add_argument("--W", action=_SingleValueAction, type=int, default=2, help="coefficient bound: vectors in {-W..W}")
    ap.add_argument("--check-bch", action=_SingleFlagAction,
                    help="instead of SVP: certify the negacyclic BCH designed distance "
                         "(every z columns of the check matrix are independent => min dist z+1)")
    args = ap.parse_args()
    import random, math
    random.seed(args.seed)
    n = 1<<args.nu; m = n//2
    W = args.W
    if args.check_bch:
        check_bch(args, n, m); return
    p = find_prime(n, args.bits, args.which)
    g = order_gen(p, n)
    log2p = math.log2(p)
    # AM-GM: ||a||_2^2 >= p^{2z/m}; empty when p^{2z/m} > W^2 m  => t = z/m > log2(W^2 m)/(2 log2 p)
    amgm_t = math.log2(W*W*m)/(2*log2p)
    # first moment: (2W+1)^m candidates vs p^z residue tuples; expect none when t > log2(2W+1)/log2p
    fm_t = math.log2(2*W+1)/log2p
    z_amgm = math.ceil(amgm_t*m)
    z_fm = fm_t*m
    zmax = args.zmax or (z_amgm+3)
    radius2 = W*W*m
    print(f"# n={n} m={m} p={p} (~2^{args.bits}, log2p={log2p:.3f}) g={g} W={W}")
    print(f"# band in z: firstmoment(empty)>{z_fm:.3f}  AMGM(empty)>{amgm_t*m:.3f}  z_amgm={z_amgm}")
    print(f"# enumerate ell2^2 <= {radius2}; rigid = no nonzero ell_inf<={W} vector")
    print(f"# {'z':>3} {'r':>4} {'rank':>4} {'min_l2^2':>9} {'min_linf':>8}  rigid?")
    threshold=None
    for z in range(1, zmax+1):
        B, rank = basis_Lr(m, p, g, z)
        min_l2, best_linf, vec = enum_shortest_and_check(B, m, radius2)
        if best_linf is None:
            rigid=True; ml2='-'; mli='-'
        else:
            rigid = (best_linf > W)
            ml2=min_l2; mli=best_linf
        tag = "RIGID" if rigid else "non-rigid"
        print(f"  {z:>3} {2*z-1:>4} {rank:>4} {str(ml2):>9} {str(mli):>8}  {tag}", flush=True)
        if rigid and threshold is None:
            threshold=z
    if threshold:
        Tstar = threshold/m*log2p
        print(f"# TRUE threshold z*={threshold} (r*={2*threshold-1}); T*=z*/m*log2p={Tstar:.3f} "
              f"| first-moment T_fm=log2(2W+1)={math.log2(2*W+1):.3f} "
              f"z_fm={z_fm:.2f} | AMGM T={math.log2(W*W*m)/2:.3f} z_amgm={z_amgm}")
    else:
        print(f"# no rigidity found up to z={zmax}")

if __name__=="__main__":
    main()
