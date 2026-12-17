cd /home/user/wt/l13/scripts/probes
# stop the main sweep once the (20,6) block is complete (13 primes); (20,5) is rerun trimmed below
while [ "$(grep -c 'n=20 d=6' _out_s16_l13_syz_census.txt)" -lt 13 ]; do sleep 15; done
pkill -f s16_l13_syz_census_run.sh; sleep 1; pkill -f 'census census 20 5'
while ! grep -q 'EXTRA DONE' _out_s16_l13_syz_census_extra.txt 2>/dev/null; do sleep 30; done
export OMP_NUM_THREADS=4
for p in 41 10061 2146482641; do ~/l13work/census census 20 5 $p; done >> _out_s16_l13_syz_census_extra.txt
echo TRIM DONE >> _out_s16_l13_syz_census_extra.txt
