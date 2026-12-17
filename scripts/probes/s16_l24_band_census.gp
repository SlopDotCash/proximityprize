\\ Swarm 2026-12-16, lane 24: exact census of the rigidity band (PARI/GP).
\\
\\ Object.  n = 2^a, h = n/2, p = 1 mod n prime, g of order n in F_p.  For z >= 1 the ideal
\\   A_z = { c in Z^h : sum_j c_j g^((2i+1) j) = 0 in F_p for i = 0..z-1 }
\\ is the lattice of the product of the z degree-one primes (p, zeta - g^(2i+1)) of
\\ Z[zeta_n] = Z[x]/(x^h + 1), written in the power basis.  det A_z = p^z.
\\ A nonzero TERNARY c in A_z gives two disjoint equal-size sets S, S' of n-th roots of unity
\\ (b = (c, -c) = 1_S - 1_S') with equal power sums p_u for u = 1..2z and b not of
\\ characteristic-zero type: a genuine accident at window K = 2z.  A nonzero c in A_z with
\\ entries in {-2..2} is the in-tree "Step B" object (grand-challenge-theory.md, section 7).
\\
\\ For each (n, p, z) the script enumerates ALL vectors of A_z of squared length <= W
\\ (Fincke-Pohst, qfminim, after LLL or BKZ) in one call, with W = Wmax unless the Gaussian
\\ heuristic predicts more than CAP vectors, in which case W is lowered in advance.  It reports
\\   lam  = squared length of a shortest nonzero vector (if reached),
\\   wt   = minimum weight of a nonzero ternary element (squared length = weight),
\\   e2   = minimum squared length of a nonzero {-2..2} element,
\\   done = the largest W for which the enumeration is complete.
\\ wt = "none" with done >= h means: no nonzero ternary element exists (complete).
\\ e2 = "none" with done >= 4h means: no nonzero {-2..2} element exists (complete).

\\ Reduction before enumeration: LLL (BKZBETA = 0, used for n = 64) or BKZ-BKZBETA
\\ (s16_l24_bkz.gp, used for n = 128).  The enumeration is exact either way.
BKZBETA = 0;
read("s16_l24_bkz.gp");

\\ log of the expected number of lattice vectors of squared length <= W (Gaussian heuristic)
log_ball_count(h, W, logdet) = (h/2)*log(Pi) - lngamma(h/2 + 1) + (h/2)*log(W) - logdet;

\\ Incremental variant (used for n = 64, INCREMENTAL = 1): enumerate W = 1, 2, ... and stop
\\ at the first W holding a ternary element, or when the count exceeds 2*CAP.
INCREMENTAL = 0;
census_incremental(n, p, z, Wmax, CAP) =
{
  my(h = n/2, g = Mod(znprimroot(p), p)^((p-1)/n));
  my(A = matrix(z, h, i, j, lift(g^((2*i-1)*(j-1)))));
  my(Kr = matkermod(A, p));
  my(H = mathnf(concat(Kr, p*matid(h))));
  my(Bm = H*qflll(H), G = Bm~*Bm);
  my(lam = -1, wt = -1, e2 = -1, done = 0, cnt = 0, W = 0, r, V, c, mx, s);
  while (W < Wmax,
    W++;
    r = qfminim(G, W, CAP + 1);
    if (r[1] > 2*CAP, break);
    cnt = r[1];
    V = r[3];
    for (k = 1, #V,
      c = Bm*V[,k];
      mx = vecmax(abs(c));
      s = norml2(c);
      if (lam < 0 || s < lam, lam = s);
      if (mx <= 1 && (wt < 0 || s < wt), wt = s);
      if (mx <= 2 && (e2 < 0 || s < e2), e2 = s));
    done = W;
    if (wt >= 0 && e2 >= 0, break));
  [lam, wt, e2, done, cnt];
}

\\ External enumerator (EXTERNAL = 1, used for n = 128): BKZ here, then the exact
\\ Schnorr-Euchner enumeration of s16_l24_enum.cpp (compiled to ./s16_l24_enum), which
\\ counts every vector of the ball and reports the minima.  Same output fields.
EXTERNAL = 0;
census_external(n, p, z, Wmax, CAP) =
{
  my(h = n/2, g = Mod(znprimroot(p), p)^((p-1)/n));
  my(A = matrix(z, h, i, j, lift(g^((2*i-1)*(j-1)))));
  my(Kr = matkermod(A, p));
  my(H = mathnf(concat(Kr, p*matid(h))));
  my(Bm = bkz(H, BKZBETA, 4), W = Wmax, ld = z*log(p), fn, out);
  while (W > 1 && log_ball_count(h, W, ld) > log(CAP), W--);
  fn = Str("/tmp/s16l24_basis_", n, "_", p, "_", z, ".txt");

  write1(fn, Str(h, "\n"));
  for (i = 1, h, write(fn, strjoin(apply(x -> Str(x), Vec(Bm[,i])), " ")));
  out = externstr(Str("./s16_l24_enum ", fn, " ", W, "; rm -f ", fn));
  my(v = eval(Vec(strsplit(out[1], " "))));
  \\ v = [count, lam, wt, e2, nodes]
  [v[2], v[3], v[4], W, v[1]];
}

census_one(n, p, z, Wmax, CAP) =
{
  if (INCREMENTAL, return(census_incremental(n, p, z, Wmax, CAP)));
  if (EXTERNAL, return(census_external(n, p, z, Wmax, CAP)));
  my(h = n/2, g = Mod(znprimroot(p), p)^((p-1)/n));
  my(A = matrix(z, h, i, j, lift(g^((2*i-1)*(j-1)))));
  my(Kr = matkermod(A, p));
  my(H = mathnf(concat(Kr, p*matid(h))));
  my(Bm = if(BKZBETA > 0, bkz(H, BKZBETA, 4), H*qflll(H)), G = Bm~*Bm);
  my(lam = -1, wt = -1, e2 = -1, done = 0, cnt = 0, W, r, V, c, mx, s, ld = z*log(p));
  \\ one enumeration at the largest radius whose heuristic count is at most CAP;
  \\ qfminim enumerates (and counts) every vector, so the radius is chosen in advance
  W = Wmax;
  while (W > 1 && log_ball_count(h, W, ld) > log(CAP), W--);
  r = qfminim(G, W, 4*CAP);
  while (r[1] > 8*CAP && W > 1, W = W - max(1, W\8); r = qfminim(G, W, 4*CAP));
  cnt = r[1];
  V = r[3];
  for (k = 1, #V,
    c = Bm*V[,k];
    mx = vecmax(abs(c));
    s = norml2(c);
    if (lam < 0 || s < lam, lam = s);
    if (mx <= 1 && (wt < 0 || s < wt), wt = s);
    if (mx <= 2 && (e2 < 0 || s < e2), e2 = s));
  done = W;
  [lam, wt, e2, done, cnt];
}

\\ All primes p = 1 mod n in [lo, hi], at most m of them (smallest first).
primes_1_mod(n, lo, hi, m) =
{
  my(L = List(), k = ceil((lo - 1)/n));
  while (#L < m && k*n + 1 <= hi,
    if (isprime(k*n + 1), listput(L, k*n + 1));
    k++);
  Vec(L);
}

\\ TERNARYONLY = 1 starts each descent at the ternary norm ceiling p^z <= h^(h/2)
\\ (no ternary element above it, by Parseval and AM-GM) instead of the {-2..2} ceiling.
TERNARYONLY = 0;

\\ Run one (n, prime list) block, z from zhi down to 1 (existence is monotone in z).
\\ For each prime stop descending once wt is found at some z (then every smaller z has one)
\\ unless allz = 1.
run_block(n, P, Wmax, CAP, allz) =
{
  my(h = n/2);
  for (t = 1, #P,
    my(p = P[t], lp = log(p)/log(2));
    \\ norm ceiling for ternary: p^z <= h^(h/2); for {-2..2}: p^z <= (4h)^(h/2)
    my(zt = floor((h/2)*log(h)/log(p)), ze = floor((h/2)*log(4*h)/log(p)));
    my(found = 0, ztop = if(TERNARYONLY, zt, ze));
    forstep (z = min(ztop, h - 1), 1, -1,
      my(R = census_one(n, p, z, Wmax, CAP));
      printf("n=%d p=%d log2p=%.2f z=%d K/n=%.4f lam=%d wt=%s e2=%s done=%d cnt=%d zt=%d ze=%d\n",
        n, p, lp, z, 2*z/n, R[1], if(R[2] < 0, "none", Str(R[2])), if(R[3] < 0, "none", Str(R[3])),
        R[4], R[5], zt, ze);
      if (R[2] >= 0, found++);
      if (!allz && found >= 2, break)));
}

\\ Bracketing search (used for n = 128): only the boundary matters, since existence is
\\ monotone in z.  Start at the counting prediction z_c (largest z with expected accident
\\ orbits >= 1/2), and move until a z with a ternary element sits directly below a z with
\\ none (complete).  Then z* = largest z with an accident is exact.
z_count(n, p) =
{
  my(h = n/2, lt = log(sum(w = 1, h, binomial(h, w)*2^w)) - log(n));
  max(0, floor((lt - log(1/2))/log(p)));
}

run_bracket(n, P, Wmax, CAP) =
{
  my(h = n/2);
  for (t = 1, #P,
    my(p = P[t], lp = log(p)/log(2), zc = z_count(n, p), zt = floor((h/2)*log(h)/log(p)));
    my(seen = Map(), z = min(max(zc + 1, 1), zt), hi = -1, lo = -1);
    while (1,
      my(R = census_one(n, p, z, Wmax, CAP));
      printf("n=%d p=%d log2p=%.2f z=%d K/n=%.4f lam=%d wt=%s e2=%s done=%d cnt=%d zt=%d zc=%d\n",
        n, p, lp, z, 2*z/n, R[1], if(R[2] < 0, "none", Str(R[2])), if(R[3] < 0, "none", Str(R[3])),
        R[4], R[5], zt, zc);
      if (R[2] >= 0,
        lo = z; if (hi == z + 1 || z >= zt, break); z++,
        if (R[4] < Wmax, break);   \\ incomplete: no verdict at this z
        hi = z; if (lo == z - 1 || z <= 1, break); z--)));
}
