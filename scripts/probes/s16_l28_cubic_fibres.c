// s16_l28_cubic_fibres.c -- lane 28: how many fibres of one degree-3 rational map lie in mu_n?
//
// Two disjoint triples S1, S2 of mu_n span the pencil <Z_S1, Z_S2> of binary cubics, i.e. the
// degree-3 map phi = Z_S1 / Z_S2; a third triple S is a fibre of the same map iff the points
// v(S) = (e1, e2, e3)(S) are collinear with v(S1), v(S2) (monic cubics form an affine 3-space).
// For every triple S1 containing the vertex 0 (rotation normalisation) we bucket all other
// triples S by the projective direction v(S) - v(S1); a bucket of size m is a degree-3 map with
// m + 1 fibres in mu_n.  Reduction mod p can only merge buckets, so the maximum computed mod p
// is an upper bound for characteristic 0; the extremal configurations are re-checked exactly in
// Z[zeta_n] by s16_l28_cubic_exact.py.
//
// usage: s16_l28_cubic_fibres n p  [dump_threshold]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 P;
static u64 mulm(u64 a,u64 b){ return (u64)((u128)a*b%P); }
static u64 powm(u64 a,u64 e){ u64 r=1; a%=P; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
static u64 invm(u64 a){ return powm(a,P-2); }
typedef struct { u64 d[3]; int a,b,c; } Ent;
static int cmpent(const void*x,const void*y){ const Ent*a=x,*b=y; for(int i=0;i<3;i++){ if(a->d[i]<b->d[i]) return -1; if(a->d[i]>b->d[i]) return 1;} return 0; }
int main(int argc,char**argv){
  int n=atoi(argv[1]); P=strtoull(argv[2],0,10); int dump = argc>3?atoi(argv[3]):1000;
  u64 z=0; for(u64 g=2;;g++){ z=powm(g,(P-1)/n); if(powm(z,n/2)!=1) break; }
  u64 *G=malloc(sizeof(u64)*n); for(int i=0;i<n;i++) G[i]=powm(z,i);
  long ntr = (long)n*(n-1)*(n-2)/6;
  Ent *E = malloc(sizeof(Ent)*ntr);
  long hist[64]={0}; int best=0;
  for(int b1=1;b1<n;b1++) for(int c1=b1+1;c1<n;c1++){
    u64 x=G[0],y=G[b1],w=G[c1];
    u64 v1[3]={ (x+y+w)%P, (mulm(x,y)+mulm(x,w)+mulm(y,w))%P, mulm(mulm(x,y),w) };
    long m=0;
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=b+1;c<n;c++){
      if(a==0||a==b1||a==c1||b==b1||b==c1||c==b1||c==c1) continue;
      u64 X=G[a],Y=G[b],W=G[c];
      u64 v[3]={ (X+Y+W)%P, (mulm(X,Y)+mulm(X,W)+mulm(Y,W))%P, mulm(mulm(X,Y),W) };
      u64 d[3]; for(int i=0;i<3;i++) d[i]=(v[i]+P-v1[i])%P;
      int f=0; while(f<3 && d[f]==0) f++;
      if(f==3){ fprintf(stderr,"equal points?\n"); continue; }
      u64 iv=invm(d[f]); for(int i=0;i<3;i++) d[i]=mulm(d[i],iv);
      E[m].d[0]=d[0];E[m].d[1]=d[1];E[m].d[2]=d[2];E[m].a=a;E[m].b=b;E[m].c=c; m++;
    }
    qsort(E,m,sizeof(Ent),cmpent);
    for(long i=0;i<m;){
      long j=i; while(j<m && cmpent(&E[i],&E[j])==0) j++;
      int mult=(int)(j-i)+1; // fibres incl. S1
      if(mult<64) hist[mult]++;
      if(mult>best) best=mult;
      if(mult>=dump){
        printf("FIBRES %d : {0,%d,%d}",mult,b1,c1);
        for(long q=i;q<j;q++) printf(" {%d,%d,%d}",E[q].a,E[q].b,E[q].c);
        printf("\n");
      }
      i=j;
    }
  }
  printf("n=%d p=%llu max fibres of a degree-3 map in mu_n (mod p): %d\n",n,(unsigned long long)P,best);
  printf("histogram (lines through a fibre containing 0, counted per base fibre):");
  for(int i=2;i<64;i++) if(hist[i]) printf(" %d:%ld",i,hist[i]);
  printf("\n");
  return 0;
}
