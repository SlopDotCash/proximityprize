cd /home/user/wt/l13/scripts/probes
while ! grep -q 'EXTRA DONE' _out_s16_l13_syz_census_extra.txt 2>/dev/null; do sleep 20; done
export OMP_NUM_THREADS=4
W=~/l13work; O=_out_s16_l13_char0_certificate.txt; : > $O
$W/census census 12 3 2146483657 $W/dump_12_3.txt > /dev/null
$W/census census 12 4 2146483657 $W/dump_12_4.txt > /dev/null
$W/census census 16 3 2146483681 $W/dump_16_3.txt > /dev/null
$W/census census 21 7 2146000123 $W/dump_21_7.txt > /dev/null
for a in "12 3" "12 4" "16 3" "16 4" "18 6" "21 7" "24 8"; do set -- $a
  ./s16_l13_char0_certificate.sh $W/census $1 $2 $W/dump_$1_$2.txt >> $O 2>&1
  python3 s16_l13_syz_dump_classify.py $1 $2 $W/dump_$1_$2.txt >> _out_s16_l13_syz_dump_classify.txt
done
echo CERT DONE >> $O
$W/census census 20 6 2146483681 $W/dump_20_6.txt > /dev/null
./s16_l13_char0_certificate.sh $W/census 20 6 $W/dump_20_6.txt >> $O 2>&1
python3 s16_l13_syz_dump_classify.py 20 6 $W/dump_20_6.txt >> _out_s16_l13_syz_dump_classify.txt
echo CERT20 DONE >> $O
