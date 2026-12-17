read("s16_l24_band_census.gp");
default(nbthreads,1);
INCREMENTAL = 1;
forstep(b=7,72,1, run_block(64, primes_1_mod(64, 2^b, 2^(b+1), 3), 32, 400000, 1));
