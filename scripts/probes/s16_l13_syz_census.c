// Lane 13 (swarm 2026-12-16): exact census of the Hilbert-Burch generator degrees of the
// syzygy module of (W_A, W_B, W_C) for pairwise disjoint d-subsets A, B, C of mu_n in F_p.
//
// For each unordered triple {A,B,C} of pairwise disjoint d-subsets of Z/n (exponents of a
// fixed element g of order n in F_p), W_S = prod_{e in S} (X - g^e).  A syzygy of PRODUCT
// degree <= D is (u,v,w), deg u,v,w <= D-d, with u W_A + v W_B + w W_C = 0.
// delta1 = least D with a nonzero syzygy; delta2 = 3d - delta1 (degree-sum law, SYZ65);
// gap = 3d - 2 delta1; iota = floor(gap/2).  Generic delta1 = floor(3d/2).
// delta1 = d  <=>  W_A, W_B, W_C linearly dependent  <=>  a pencil with three fibres of d
// distinct sites of mu_n ("split pencil" / floor-attained class).
//
// usage:  census n d p [dumpfile]     full enumeration, histogram of delta1; optionally dump
//                                     every triple with delta1 < floor(3d/2) as "A B C delta1"
//         verify n d p listfile       recompute delta1 for the listed triples at this prime
// Requires p < 2^31, p = 1 mod n.  Build: gcc -O2 -fopenmp -o s16_l13_syz_census s16_l13_syz_census.c
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static u64 P; static double PINV;
static inline u64 mulm(u64 a, u64 b){
  u64 x=a*b; u64 q=(u64)((double)x*PINV); int64_t r=(int64_t)(x-q*P);
  while(r<0) r+=P; while(r>=(int64_t)P) r-=P; return (u64)r; }
static u64 powm(u64 a, u64 e){ u64 r=1; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
static u64 invm(u64 a){ int64_t t=0,nt=1,r=P,nr=a; while(nr){ int64_t q=r/nr,x=t-q*nt; t=nt; nt=x; x=r-q*nr; r=nr; nr=x; } return (u64)(t<0?t+(int64_t)P:t); }
static int NN, DD; static u64 root[64];
#define MAXD 12
#define MAXR 20
static void wpoly(uint32_t S, u64 *w){
  int deg=0; w[0]=1;
  for(int e=0;e<NN;e++) if(S>>e&1){
    u64 r=root[e]; u64 nw[MAXD+2];
    nw[deg+1]=w[deg];
    for(int i=deg;i>=1;i--) nw[i]=(w[i-1] + P - mulm(r,w[i]))%P;
    nw[0]=mulm(P-r,w[0]);
    deg++; memcpy(w,nw,sizeof(u64)*(deg+1));
  }
}
typedef struct { int np; int rows; int piv[MAXR]; u64 B[MAXR][MAXR]; } ech;
// add the shifts X^i W (i<m) of w to the echelon basis; return 1 if a dependency appears
static int add_cols(ech *E,const u64 *w,int m){
  int rows=E->rows;
  for(int i=0;i<m;i++){
    u64 v[MAXR]; memset(v,0,sizeof(u64)*rows); for(int j=0;j<=DD;j++) v[i+j]=w[j];
    for(int k=0;k<E->np;k++){ u64 f=v[E->piv[k]]; if(f){ const u64 *b=E->B[k]; u64 nf=P-f;
        for(int r=0;r<rows;r++) v[r]=(v[r]+mulm(nf,b[r]))%P; } }
    int pr=-1; for(int r=0;r<rows;r++) if(v[r]){ pr=r; break; }
    if(pr<0) return 1;
    u64 iv=invm(v[pr]); for(int r=0;r<rows;r++) E->B[E->np][r]=mulm(v[r],iv);
    E->piv[E->np++]=pr;
  }
  return 0;
}
// does a nonzero syzygy of product degree <= D exist?
static int has_syz(const u64 *wa,const u64 *wb,const u64 *wc,int D){
  int m=D-DD+1; if(3*m>D+1) return 1;
  ech E; E.np=0; E.rows=D+1;
  return add_cols(&E,wa,m)||add_cols(&E,wb,m)||add_cols(&E,wc,m);
}
static int delta1_of(const u64*wa,const u64*wb,const u64*wc){
  int gen=(3*DD)/2; int D=gen;
  while(D>DD && has_syz(wa,wb,wc,D-1)) D--;
  return D;
}
// enumerate d-subsets of mask R: fill out[], return count
static long subsets_of(uint32_t R,int d,uint32_t *out){
  int pos[32],m=0; for(int e=0;e<NN;e++) if(R>>e&1) pos[m++]=e;
  if(m<d) return 0; long cnt=0;
  uint32_t c=(1u<<d)-1;
  while(c<(1u<<m)){
    uint32_t S=0,t=c; while(t){ int b=__builtin_ctz(t); S|=1u<<pos[b]; t&=t-1; }
    out[cnt++]=S;
    uint32_t x=c&-c, y=c+x; c=(((c^y)>>2)/x)|y;
  }
  return cnt;
}
int main(int argc,char**argv){
  if(argc<5 || argc>6 || (strcmp(argv[1],"census") &&
      (strcmp(argv[1],"verify") || argc!=6))){ fprintf(stderr,"usage: census|verify n d p [file]\n"); return 2; }
  NN=atoi(argv[2]); DD=atoi(argv[3]); P=strtoull(argv[4],0,10);
  if(NN<3 || NN>31 || DD<1 || DD>MAXD || 3*DD>NN || P<2){
    fprintf(stderr,"need 1 <= d, 3d <= n <= 31 and a prime p\n"); return 2;
  }
  PINV=1.0/(double)P;
  if((P-1)%NN || P>=(1ull<<31)){ fprintf(stderr,"need p = 1 mod n, p < 2^31\n"); return 2; }
  for(u64 q=2;q*q<=P;q++) if(P%q==0){ fprintf(stderr,"need prime p\n"); return 2; }
  u64 g=0; for(u64 h=2;h<P;h++){ g=powm(h,(P-1)/NN); int ok=1;
    for(int q=2;q<=NN;q++) if(NN%q==0){ int pr=1; for(int t=2;t*t<=q;t++) if(q%t==0) pr=0;
      if(pr && powm(g,NN/q)==1) ok=0; }
    if(ok) break; }
  root[0]=1; for(int e=1;e<NN;e++) root[e]=mulm(root[e-1],g);
  int gen=(3*DD)/2;
  if(!strcmp(argv[1],"verify")){
    FILE*f=fopen(argv[5],"r"); unsigned a,b,c; int d1; long tot=0,same=0,lower=0,higher=0;
    if(!f){ perror(argv[5]); return 2; }
    long hist[64]={0};
    char line[128], extra;
    while(fgets(line,sizeof(line),f)){
      if(sscanf(line,"%x %x %x %d %c",&a,&b,&c,&d1,&extra)!=4 ||
         ((a|b|c)>>NN) || (a&b) || (b&c) || (a&c) ||
         __builtin_popcount(a)!=DD || __builtin_popcount(b)!=DD || __builtin_popcount(c)!=DD){
        fprintf(stderr,"invalid dump record %ld\n",tot+1); fclose(f); return 2;
      }
      u64 wa[MAXD+2],wb[MAXD+2],wc[MAXD+2]; wpoly(a,wa); wpoly(b,wb); wpoly(c,wc);
      int e=delta1_of(wa,wb,wc); tot++; hist[e]++;
      if(e==d1) same++; else if(e<d1) lower++; else higher++; }
    if(ferror(f)){ perror(argv[5]); fclose(f); return 2; }
    fclose(f);
    printf("verify n=%d d=%d p=%llu g=%llu listed=%ld same=%ld lower=%ld higher=%ld | delta1 hist:",NN,DD,(unsigned long long)P,(unsigned long long)g,tot,same,lower,higher);
    for(int i=DD;i<=gen;i++) printf(" %d:%ld",i,hist[i]); printf("\n"); return 0;
  }
  uint32_t full=(1u<<NN)-1;
  // The submask buffers below each hold at most four million entries.
  u64 count=1;
  for(int i=1;i<=DD;i++) count=count*(NN-i+1)/i;
  if(count>4000000){ fprintf(stderr,"too many subsets for census\n"); return 2; }
  uint32_t *As=malloc(sizeof(uint32_t)*4000000); long nA=subsets_of(full,DD,As);
  long hist[64]={0}; long total=0;
  FILE*dump = argc>5? fopen(argv[5],"w"):NULL;
  if(argc>5 && !dump){ perror(argv[5]); return 2; }
  #pragma omp parallel
  {
    uint32_t *Bs=malloc(sizeof(uint32_t)*4000000), *Cs=malloc(sizeof(uint32_t)*4000000);
    long lh[64]={0}; long lt=0;
    #pragma omp for schedule(dynamic,8)
    for(long ia=0;ia<nA;ia++){
      uint32_t A=As[ia]; int la=__builtin_ctz(A);
      uint32_t R1=full & ~A & ~((2u<<la)-1);           // sites above min(A), not in A
      u64 wa[MAXD+2]; wpoly(A,wa);
      int m=gen-DD;                                     // shifts at product degree gen-1
      ech EA; EA.np=0; EA.rows=gen; add_cols(&EA,wa,m);
      long nB=subsets_of(R1,DD,Bs);
      for(long ib=0;ib<nB;ib++){
        uint32_t B=Bs[ib]; int lb=__builtin_ctz(B);
        uint32_t R2=R1 & ~B & ~((2u<<lb)-1);
        long nC=subsets_of(R2,DD,Cs); if(!nC) continue;
        u64 wb[MAXD+2]; wpoly(B,wb);
        ech EB=EA; int depAB=add_cols(&EB,wb,m);
        for(long ic=0;ic<nC;ic++){
          uint32_t C=Cs[ic]; u64 wc[MAXD+2]; wpoly(C,wc); lt++;
          int dep=depAB; if(!dep){ ech EC=EB; dep=add_cols(&EC,wc,m); }
          if(!dep){ lh[gen]++; continue; }
          int D=delta1_of(wa,wb,wc); lh[D]++;
          if(dump && D<gen){
            #pragma omp critical
            fprintf(dump,"%x %x %x %d\n",A,B,C,D);
          }
        }
      }
    }
    #pragma omp critical
    { for(int i=0;i<64;i++) hist[i]+=lh[i]; total+=lt; }
    free(Bs); free(Cs);
  }
  printf("census n=%d d=%d p=%llu g=%llu triples=%ld gen_delta1=%d | delta1 hist:",NN,DD,(unsigned long long)P,(unsigned long long)g,total,gen);
  for(int i=DD;i<=gen;i++) printf(" %d:%ld",i,hist[i]);
  printf("\n");
  if(dump && (ferror(dump) || fclose(dump))){ perror(argv[5]); return 2; }
  return 0;
}
