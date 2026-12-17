#!/bin/bash
# Lane 22 sweeps. Run from the checkout root. Outputs under scripts/probes/.
# Stage 1: brute-force cross-check of the line method on cells small enough to enumerate.
# Stage 2: n = 16 sweeps over all primes p = 1 mod 16 below 100,000 and a log-spaced sample to 2^30.
# Stage 3: the same cells over F_{p^2} (base change).
# Stage 4: analysis.
set -euo pipefail
W=${L22WORK:-$HOME/l22work}
mkdir -p "$W"
g++ -O3 -march=native -fopenmp -o "$W/domain_compare" scripts/probes/s16_l22_domain_compare.cpp
g++ -O3 -march=native -fopenmp -o "$W/small_cases" scripts/probes/s16_l22_small_cases.cpp
g++ -O3 -o "$W/brute" scripts/probes/s16_l22_bruteforce_check.cpp
BIN=$W/small_cases
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}

{
  for cell in "8 4 3 17" "8 4 3 41" "8 2 4 17" "8 2 5 17" "16 12 3 17" "16 12 3 97" "16 12 2 17" "16 10 4 17"; do
    set -- $cell
    b=$("$W/brute" $1 $2 $3 $4 | sed 's/.*L=//')
    # the line method needs r | N-2 with r = N-e; cells that do not satisfy it are brute force only
    if (( ( $1 - $2 - 2 ) % ( $1 - $2 - $3 ) == 0 )); then
      l=$("$BIN" $1 $2 $3 2 0 $4 | awk '!/^#/ {print $2}')
      [[ -n "$l" && "$l" == "$b" ]] && v=PASS || v=FAIL
      echo "n=$1 k=$2 e=$3 p=$4  brute L=$b  line-method L=$l  $v"
      [[ "$v" == PASS ]] || exit 1
    else
      echo "n=$1 k=$2 e=$3 p=$4  brute L=$b  (line method not applicable)"
    fi
  done
} > scripts/probes/_out_s16_l22_bruteforce_check.txt

python3 - > "$W/primes16.txt" <<'PY'
def is_p(m):
    if m < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if m % q == 0: return m == q
    d, s = m-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a,d,m)
        if x in (1,m-1): continue
        for _ in range(s-1):
            x = x*x % m
            if x == m-1: break
        else: return False
    return True
ps = [p for p in range(17, 100000, 16) if is_p(p)]
# log-spaced sample above 10^5: first prime = 1 mod 16 after 10^5 * 2^(j/4)
x = 100000.0
while x < 2**30 - 2**20:
    m = int(x); m += (1 - m) % 16
    while not is_p(m): m += 16
    ps.append(m); x *= 2 ** 0.25
print(" ".join(map(str, sorted(set(ps)))))
PY
PR=$(cat "$W/primes16.txt")
"$BIN" 16 8 5 5 20000000 $PR > scripts/probes/_out_s16_l22_small_cases_n16_k8_e5.txt
"$BIN" 16 10 4 2 0 $PR > scripts/probes/_out_s16_l22_small_cases_n16_k10_e4.txt
"$BIN" 16 6 6 2 0 $PR > scripts/probes/_out_s16_l22_small_cases_n16_k6_e6.txt
"$BIN" 16 12 3 2 0 $PR > scripts/probes/_out_s16_l22_small_cases_n16_k12_e3.txt

# base change: mu_16 inside F_p (first nine) and mu_16 only in F_{p^2} (last six)
EXT="17x 97x 113x 193x 241x 257x 337x 353x 401x 41x 73x 89x 137x 233x 281x"
{
  "$BIN" 16 8 5 4 10000000 $EXT
  "$BIN" 16 10 4 4 10000000 $EXT
  "$BIN" 16 6 6 4 10000000 $EXT
  "$BIN" 16 12 3 4 10000000 $EXT
} > scripts/probes/_out_s16_l22_small_cases_n16_extension_fields.txt

python3 scripts/probes/s16_l22_analyse_small_cases.py > scripts/probes/_out_s16_l22_analyse_small_cases.txt
echo SWEEPS DONE
