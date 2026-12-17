cd /home/user/wt/l13/scripts/probes
while pgrep -f s16_l13_syz_census_run.sh >/dev/null; do sleep 20; done
export OMP_NUM_THREADS=4
O=_out_s16_l13_syz_census_extra.txt
bigp() { python3 -c "
import sys
n=int(sys.argv[1]); lo=int(sys.argv[2]); p=lo-(lo%n)+1
def isp(m):
    i=2
    while i*i<=m:
        if m%i==0: return False
        i+=1
    return True
while not isp(p): p+=n
print(p)" $1 $2; }
for p in 17 97 193 1000033 2146483681; do ~/l13work/census census 16 3 $p; done >> $O
for p in 43 127 1009 $(bigp 21 1000000) $(bigp 21 2146000000); do ~/l13work/census census 21 7 $p; done >> $O
~/l13work/census census 16 4 2146483681 ~/l13work/dump_16_4.txt >> $O
~/l13work/census census 18 6 2146483657 ~/l13work/dump_18_6.txt >> $O
~/l13work/census census 24 8 2146483657 ~/l13work/dump_24_8.txt >> $O
echo EXTRA DONE >> $O
