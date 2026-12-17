"""Exact arithmetic after the dual-pole orientation census and norm bound."""
from math import comb

N = 23125839625857636375866681264198123520
E = 23224916803846013329711220740532994048
M = (3*N-E+511)//512
F = [1]
for level in range(6):
    F = [sum(F[h-i]**2 for i in range(3) if 0<=h-i<len(F)) for h in range(len(F)+2)]
A = F[6]
U = N//512 + A*2**64
assert A == 2163685631571 and M <= 2*U <= 2*M
incidents = 2*(comb(U,2)+comb(M-U,2))
print("M",M,"A",A,"U",U)
for gain, cap in [(21,104),(30,104),(512,109),(1000,112),(1100,115),(1111,125)]:
    r = 2**22//gain
    L = 2**128//r
    a,b = divmod(M,L)
    pairs = L*comb(a,2)+b*a
    assert r*gain <= 2**22 and (2*r-1)*M*M < 2**254 and L < M
    bad = incidents//(128*pairs)
    assert bad < 2**cap
    print(gain,520093697-gain,r,L,a,pairs,bad,cap)
