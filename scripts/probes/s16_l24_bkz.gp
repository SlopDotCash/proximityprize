\\ Minimal BKZ for integral column bases, used by s16_l24_band_census.gp.
\\ Projected blocks come from matqr (floating, 38 digits); the shortest vector of a block is
\\ found by qfminim with flag 2; insertion and cleanup use exact qflll with flag 4.
bkz_tour(B, beta) =
{
  my(n = #B, changed = 0, QR, R, Gb, r, y, v, k2, M);
  for (k = 1, n - 1,
    k2 = min(k + beta - 1, n);
    QR = matqr(B*1.);
    R = QR[2];
    my(Rb = matrix(k2 - k + 1, k2 - k + 1, i, j, R[k + i - 1, k + j - 1]));
    Gb = Rb~*Rb;
    r = qfminim(Gb, Gb[1,1]*(1 - 1e-6), 1, 2);
    if (r[1] > 0,
      y = r[3][,1];
      v = B[, k..k2]*y;
      M = concat(concat(if(k > 1, B[, 1..k-1], [;]), v), B[, k..n]);
      M = M*qflll(M, 4)[2];
      B = M;
      changed++));
  [B, changed];
}

bkz(B, beta, tours) =
{
  my(t = 0, res);
  B = B*qflll(B);
  while (t < tours,
    res = bkz_tour(B, beta);
    B = res[1];
    t++;
    if (res[2] == 0, break));
  B;
}
