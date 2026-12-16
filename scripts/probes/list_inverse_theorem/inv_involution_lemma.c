/* Involution lemma check (exact arithmetic modulo a prime P = 1 mod n).
   For n = 2^nu, enumerate every Moebius involution g of P^1 determined by two disjoint
   2-cycles {a,b}, {c,d} inside mu_n (rotation-normalised: a = zeta^0), written as the
   symmetric (1,1)-relation Q(x,y) = A xy - B (x+y) + C = 0, (A,B,C) = cross product of
   (ab, -(a+b), 1) and (cd, -(c+d), 1).  Types:
     B == 0            : x -> (C/A)/x  ("c/x", dihedral reflection)
     A == 0 && C == 0  : x -> -x       ("-x", dihedral rotation by pi)
     otherwise         : "other".
   For each involution count the 2-cycles {x, g(x)} with x != g(x), both in mu_n.
   Report the maximum per type and a histogram for "other".
   Usage: inv_involution_lemma nu   (P chosen automatically as the first prime 1 mod 2^nu above 2^61) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 P;
static inline u64 mulm(u64 a,u64 b){return (u64)((u128)a*b%P);}
static inline u64 addm(u64 a,u64 b){u64 c=a+b; return c>=P?c-P:c;}
static inline u64 subm(u64 a,u64 b){return a>=b?a-b:a+P-b;}
static u64 powm(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
static u64 invm(u64 a){return powm(a,P-2);}
static int isprime(u64 n){ if(n<2) return 0; u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  u64 bases[]={2,3,5,7,11,13,17,19,23,29,31,37}; u64 saveP=P; P=n; int ok=1;
  for(int i=0;i<12&&ok;i++){ u64 a=bases[i]%n; if(!a) continue; u64 x=powm(a,d); if(x==1||x==n-1) continue; int f=0; for(int r=1;r<s;r++){ x=mulm(x,x); if(x==n-1){f=1;break;} } if(!f) ok=0; }
  P=saveP; return ok; }
int main(int argc,char**argv){
  char *end=NULL;
  long nu_in = argc==2 ? strtol(argv[1],&end,10) : 0;
  if(argc!=2 || end==argv[1] || *end!='\0' || nu_in<2 || nu_in>7){ fprintf(stderr,"usage: inv_involution_lemma nu (2 <= nu <= 7)\n"); return 2; }
  int nu=(int)nu_in; int n=1<<nu;
  u64 cand=((1ULL<<61)/n+1)*n+1; while(!isprime(cand)) cand+=n; P=cand;
  /* primitive n-th root */
  u64 z=0; for(u64 g=2;;g++){ z=powm(g,(P-1)/n); if(powm(z,n/2)!=1) break; }
  u64 *pt=malloc(sizeof(u64)*n); for(int i=0;i<n;i++) pt[i]=powm(z,i);
  long long maxc[3]={0,0,0}; long long hist[64]={0}; long long ninv=0;
  int ex_other[16]; int exn=0; long long exA=0,exB=0,exC=0;
  for(int b=1;b<n;b++){
    u64 a0=pt[0], b0=pt[b];
    u64 s1=addm(a0,b0), p1=mulm(a0,b0);
    for(int c=0;c<n;c++){ if(c==0||c==b) continue;
      for(int d=c+1;d<n;d++){ if(d==0||d==b) continue;
        u64 s2=addm(pt[c],pt[d]), p2=mulm(pt[c],pt[d]);
        /* v1=(p1, -s1, 1), v2=(p2,-s2,1); (A,B',C) = v1 x v2 where Q = A xy + B' (x+y) + C */
        u64 m1=subm(0,s1), m2=subm(0,s2);
        u64 A=subm(mulm(m1,1),mulm(1,m2));      /* v1y*v2z - v1z*v2y */
        u64 Bp=subm(mulm(1,p2),mulm(p1,1));     /* v1z*v2x - v1x*v2z */
        u64 C=subm(mulm(p1,m2),mulm(m1,p2));    /* v1x*v2y - v1y*v2x */
        /* Q = A xy + Bp (x+y) + C ; so B = -Bp in the convention A xy - B(x+y) + C */
        u64 B=subm(0,Bp);
        ninv++;
        int type = (B==0)?0:((A==0&&C==0)?1:2);
        /* degenerate check B^2 == AC */
        if(mulm(B,B)==mulm(A,C)) { continue; }
        /* count 2-cycles: y = (B x - C)/(A x - B) */
        int cnt=0;
        for(int i=0;i<n;i++){ u64 x=pt[i]; u64 den=subm(mulm(A,x),B); if(den==0) continue;
          u64 num=subm(mulm(B,x),C); if(num==0) continue;
          if(num==mulm(x,den)) continue; /* fixed point y == x */
          u64 t=num, s=den; for(int r=0;r<nu;r++){ t=mulm(t,t); s=mulm(s,s);} if(t==s) cnt++; }
        cnt/=2;
        if(cnt>maxc[type]) maxc[type]=cnt;
        if(type==2){ hist[cnt]++; if(cnt>=4 && exn<1){ exn=1; ex_other[0]=b; ex_other[1]=c; ex_other[2]=d; exA=A; exB=B; exC=C; } }
      }}
  }
  printf("n=%d P=%llu involutions(enumerated with repetition)=%lld\n",n,(unsigned long long)P,ninv);
  printf("max 2-cycles: c/x type %lld, -x type %lld, other %lld\n",maxc[0],maxc[1],maxc[2]);
  printf("histogram (other type, counted with repetition):");
  for(int i=0;i<64;i++) if(hist[i]) printf(" %d:%lld",i,hist[i]);
  printf("\n");
  if(exn) printf("EXCEPTION: other-type involution with >=4 two-cycles from pairs {0,%d},{%d,%d}\n",ex_other[0],ex_other[1],ex_other[2]);
  return 0;
}
