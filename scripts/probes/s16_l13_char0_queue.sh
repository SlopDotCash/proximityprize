#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
W=${L13WORK:-"$HOME/l13work"}
[[ -x "$W/census" ]] || { echo "Build $W/census first" >&2; exit 1; }
# First run s16_l13_syz_census_extra.sh to produce the three larger dumps.
for pair in 16_4 18_6 24_8; do
  if [[ ! -s "$W/dump_$pair.txt" ]]; then
    echo "Missing $W/dump_$pair.txt. Run s16_l13_syz_census_extra.sh first." >&2
    exit 1
  fi
done
O=_out_s16_l13_char0_certificate.txt
: > "$O"
: > _out_s16_l13_syz_dump_classify.txt
"$W/census" census 12 3 2146483657 "$W/dump_12_3.txt" > /dev/null
"$W/census" census 12 4 2146483657 "$W/dump_12_4.txt" > /dev/null
"$W/census" census 16 3 2146483681 "$W/dump_16_3.txt" > /dev/null
"$W/census" census 21 7 2146000123 "$W/dump_21_7.txt" > /dev/null
for a in "12 3" "12 4" "16 3" "16 4" "18 6" "21 7" "24 8"; do set -- $a
  ./s16_l13_char0_certificate.sh "$W/census" $1 $2 "$W/dump_$1_$2.txt" >> $O 2>&1
  python3 s16_l13_syz_dump_classify.py $1 $2 "$W/dump_$1_$2.txt" >> _out_s16_l13_syz_dump_classify.txt
done
echo CERT DONE >> $O
"$W/census" census 20 6 2146483681 "$W/dump_20_6.txt" > /dev/null
./s16_l13_char0_certificate.sh "$W/census" 20 6 "$W/dump_20_6.txt" >> $O 2>&1
python3 s16_l13_syz_dump_classify.py 20 6 "$W/dump_20_6.txt" >> _out_s16_l13_syz_dump_classify.txt
echo CERT20 DONE >> $O
