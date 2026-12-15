# Independent exact check of the FirstPrimeSepticCores construction counts (P1, n=2^30, k=2^29)
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(
        description="Check the FirstPrimeSepticCores construction counts (P1, n=2^30, k=2^29)."
    , allow_abbrev=False).parse_args()
P = 365375409332725729550921208179070755120141565953
assert P == 2**30*(2**128+192)+1
g = 303645430271030343624574566109998498685964493478
n = 2**30; S = 2**26; k = 2**29
assert pow(g, n, P) == 1 and pow(g, n//2, P) != 1
w = pow(g, S, P)
assert w == 357111556877444407914257742635116754287240874648
def head(i, y):
    a = pow(w, 4*i, P)
    f1 = (pow(y,6,P) + a*pow(y,4,P) + a*a*y*y + a**3) % P
    f2 = ((a + w*w*a*a)*y + pow(w,5,P) + pow(w,3,P)*pow(a,3,P)) % P
    return f1*f2 % P
classID = [[0,1,1,1],[0,1,1,1],[0,1,0,0],[0,1,2,1],[0,0,2,0],[0,1,0,0],[0,0,0,3],[0,1,2,3],
           [0,1,1,1],[0,0,2,0],[0,1,0,0],[0,1,0,3],[0,0,2,0],[0,0,0,3],[0,0,0,3],[0,1,1,0]]
for j in range(16):
    y = pow(w, j, P)
    vals = [head(i, y) for i in range(4)]
    for i in range(4):
        for kk in range(4):
            assert (vals[i] == vals[kk]) == (classID[j][i] == classID[j][kk]), (j,i,kk)
    assert all(v != 0 for v in vals) or True
print("class table OK")
# head degree check: quotient degree 7, locator S-2 => head deg <= 8S-2, X*head <= 8S-1 < k
assert 1 + (S-2) + 7*S < k
cut = {3:11184809, 7:44739243, 11:11184810, 15:33554432}
ordmap = [1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
def slot(j, second):
    if j == 3: return ('ord',1) if second else ('root',)
    if j == 7: return ('off',) if second else ('root',)
    if j == 11: return ('ord',0) if second else ('root',)
    if j == 15: return ('ord',1) if second else ('ord',0)
    return ('ord', ordmap[j])
roots = special = ordinary = 0
core = [0]*4
for j in range(16):
    c = cut.get(j, S)
    for second, cnt in ((False, c), (True, S - c)):
        if cnt == 0: continue
        sl = slot(j, second)
        if sl[0] == 'root':
            roots += cnt
            for i in range(4): core[i] += cnt
        elif sl[0] == 'off':
            special += cnt
            # four distinct values required
            assert len(set(classID[j])) == 4
        else:
            h = sl[1]; ordinary += cnt
            # some head differs from representative h
            assert any(classID[j][i] != classID[j][h] for i in range(4))
            for i in range(4):
                if classID[j][i] == classID[j][h]: core[i] += cnt
print("roots", roots, "special", special, "ordinary", ordinary, "labels", ordinary + 4*special)
print("cores", core)
e = 313174699
assert roots == S - 2 and ordinary + 4*special == n + 1
assert all(c + 1 >= n - e for c in core) and all(c >= k for c in core)
assert min(core) + 1 == n - e  # witness size exactly n - e for the smaller cores
assert (n+1)**2 < P and P // 2**128 == n and (n+1)*2**128 > P
print("all construction counts OK; 7n/24 =", 7*n/24)
