// s16_l28_coset_family.c -- lane 28: exact optimum of the family "product class + one anchor coset"
// at agreement k+2 on mu_n (n <= 32), restricted to members meeting the anchor coset E in one point.
//
// Word: w(x) = x^k + c'/x off E (product centre), arbitrary spikes t_y on E (|E| = h, a coset of mu_h).
// A codeword at agreement k+2 whose agreement set A meets E in exactly {y} has A \ E = B, |B| = k+1,
// with prod(B) fixed by c' and Z_B(y) = t'_y (a value fixed by the spike t_y).  So the number of
// such members is  sum_{y in E} #{B : prod B = P, Z_B(y) = t'_y}; we maximise it over P and the t'_y:
//   total(P) = sum_y max_t N(P, y, t).
// usage: s16_l28_coset_family n k h p
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static u64 P_;
static u64 mulm(u64 a,u64 b){ return (a*b)%P_; }
static u64 powm(u64 a,u64 e){ u64 r=1; a%=P_; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
typedef struct { u64 key; int cnt; } Ent;
static int cmpk(const void*a,const void*b){ u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  int n=atoi(argv[1]), k=atoi(argv[2]), h=atoi(argv[3]); P_=strtoull(argv[4],0,10);
  u64 z=0; for(u64 g=2;;g++){ z=powm(g,(P_-1)/n); if(powm(z,n/2)!=1) break; }
  u64 G[64]; for(int i=0;i<n;i++) G[i]=powm(z,i);
  int inE[64]={0}; int E[64]; int ne=0; for(int j=0;j<h;j++){ E[ne++]=j*(n/h); inE[j*(n/h)]=1; }
  int pts[64]; int m=0; for(int i=0;i<n;i++) if(!inE[i]) pts[m++]=i;
  int b=k+1;
  // enumerate b-subsets of pts
  long cap=1; for(int i=0;i<b;i++) cap=cap*(m-i)/(i+1);
  fprintf(stderr,"n=%d k=%d h=%d subsets=%ld\n",n,k,h,cap);
  // keys: (P exponent sum mod n) * h + y index, value  -> pack: we store per (P,y) arrays of values
  u64 **vals = malloc(sizeof(u64*)*n*h); long *nv = calloc(n*h,sizeof(long));
  for(int q=0;q<n*h;q++) vals[q]=malloc(sizeof(u64)*(cap/n*2+1024));
  long *capq = malloc(sizeof(long)*n*h); for(int q=0;q<n*h;q++) capq[q]=cap/n*2+1024;
  int idx[64]; for(int i=0;i<b;i++) idx[i]=i;
  while(1){
    int es=0; for(int i=0;i<b;i++) es+=pts[idx[i]]; es%=n;
    for(int yi=0;yi<h;yi++){
      u64 y=G[E[yi]]; u64 v=1;
      for(int i=0;i<b;i++) v=mulm(v,(y+P_-G[pts[idx[i]]])%P_);
      int q=es*h+yi;
      if(nv[q]==capq[q]){ capq[q]*=2; vals[q]=realloc(vals[q],sizeof(u64)*capq[q]); }
      vals[q][nv[q]++]=v;
    }
    int i=b-1; while(i>=0 && idx[i]==m-b+i) i--;
    if(i<0) break;
    idx[i]++; for(int j=i+1;j<b;j++) idx[j]=idx[j-1]+1;
  }
  int bestP=-1; long besttot=-1; u64 bestt[64]; u64 curt[64];
  for(int es=0;es<n;es++){
    long tot=0; long per[64];
    for(int yi=0;yi<h;yi++){
      int q=es*h+yi; qsort(vals[q],nv[q],sizeof(u64),cmpk);
      long mx=0; for(long i=0;i<nv[q];){ long j=i; while(j<nv[q]&&vals[q][j]==vals[q][i]) j++; if(j-i>mx){ mx=j-i; curt[yi]=vals[q][i]; } i=j; }
      per[yi]=mx; tot+=mx;
    }
    printf("product exponent %2d: class size %ld, per-anchor max multiplicities",es,nv[es*h]);
    for(int yi=0;yi<h;yi++) printf(" %ld",per[yi]);
    printf("  total %ld\n",tot);
    if(tot>besttot){ besttot=tot; bestP=es; for(int yi=0;yi<h;yi++) bestt[yi]=curt[yi]; }
  }
  printf("BEST one-point members: %ld (product exponent %d)\n",besttot,bestP);
  // second pass: distinct codewords = distinct B meeting at least one target (a B meeting two targets y, y'
  // gives one codeword agreeing on B + {y, y'}); this is a rigorous lower bound on the list size of WORD.
  { long distinct=0, multi=0; for(int i=0;i<b;i++) idx[i]=i;
    while(1){
      int es=0; for(int i=0;i<b;i++) es+=pts[idx[i]]; es%=n;
      if(es==bestP){ int hits=0;
        for(int yi=0;yi<h;yi++){ u64 y=G[E[yi]], v=1; for(int i=0;i<b;i++) v=mulm(v,(y+P_-G[pts[idx[i]]])%P_); if(v==bestt[yi]) hits++; }
        if(hits) distinct++; if(hits>1) multi++; }
      int i=b-1; while(i>=0 && idx[i]==m-b+i) i--; if(i<0) break;
      idx[i]++; for(int j=i+1;j<b;j++) idx[j]=idx[j-1]+1;
    }
    printf("DISTINCT codewords from the family: %ld (of which %ld agree on two or more coset points)\n",distinct,multi);
  }
  // the optimal word: w(x) = x^k + c'/x off E, c' = Z_B(0) = (-1)^{k+1} zeta^{bestP}; spikes from targets
  u64 cp = powm(z,bestP); if((k+1)%2) cp=(P_-cp)%P_;
  printf("WORD");
  for(int x=0;x<n;x++){
    u64 X=G[x], v;
    if(!inE[x]) v=(powm(X,k)+mulm(cp,powm(X,P_-2)))%P_;
    else { int yi=0; while(E[yi]!=x) yi++; v=mulm((powm(X,k+1)+cp+P_-bestt[yi])%P_, powm(X,P_-2)); }
    printf(" %llu",(unsigned long long)v);
  }
  printf("\n");
  return 0;
}
