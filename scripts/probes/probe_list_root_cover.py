"""Exact slot comparisons for arbitrary half-grid supports."""
from fractions import Fraction
from math import comb
N=2**30
D=N//2-1
A=722281590

def cost(m,v):
    closed=(v+1)*comb(m+1,2)-sum(max(0,2*i+1-m)*max(0,i+v+1-m) for i in range(m))
    direct=sum(min(m-i,min(i,j)-max(0,j-v)+1) for i in range(m) for j in range(i+v+1))
    if closed!=direct:raise ArithmeticError('rank comparison')
    return closed

def verify(r,t,b,v,e,cap):
    if N//2+2*e>=3*A-N-D: raise ArithmeticError('matching')
    cutoff=r*A-((r-t)*(N//2+e))//2
    source=sum(max(0,cutoff-D*j-(D-1)*k) for k in range(v+1) for j in range(b-k+1))
    c1,c2=cost(r,v),cost(t,v)
    surplus=source-(N//2)*(c1+c2)
    vcount=(b+1)*(v+1)-v*(v+1)//2
    ts=(v+1)*b*(b+1)//2-v*(v-1)*(v+1)//6
    conservative=vcount*cutoff-D*ts-(N//2)*(c1+c2)
    bound=2*b*v-v*v+b+D*(4*b*v-2*b-2*v*v)+Fraction(v*(N-D),A-D)
    if not (0<conservative<=surplus and bound<=cap*N and max(cutoff+1,2*b**3+2)<2**254):
        raise ArithmeticError('interpolation or population')
    print('r,t,b,v,e',r,t,b,v,e,'cutoff',cutoff,'ranks',c1,c2,'surplus',surplus,
          'lower',conservative,'bound',int(bound),'multiple',cap)

if __name__=='__main__':
    print('adjacent union',3*A-N-D)
    verify(152,96,176,35,0,10919)
    verify(695,448,811,163,N//200,237006)
