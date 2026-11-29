/* Exhaustive enumeration of rich hyperplanes for agreement-(k+1) lists on mu_16 (r = 1).
   C port of rich_hyperplanes.py, bottom-up by level, arithmetic modulo a 62-bit prime p.
   Usage: richc e rho_top p
   e = N-1 (error radius), rho_top = target raw count (e.g. AK+1).  Prints every top-level hyperplane
   with raw count >= rho_top together with its true list size (distinct minimal error supports).
   Reduction modulo p can only create incidences, so a characteristic-0 hyperplane with raw count
   >= rho_top reduces to one found here. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
#ifndef S
#define S 16
#endif
static u64 P;
static inline u64 mulm(u64 a, u64 b){ return (u64)((u128)a*b % P); }
static inline u64 addm(u64 a, u64 b){ u64 c=a+b; return c>=P?c-P:c; }
static inline u64 subm(u64 a, u64 b){ return a>=b? a-b : a+P-b; }
static u64 powm(u64 a, u64 e){ u64 r=1; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
static u64 invm(u64 a){ return powm(a, P-2); }

static u64 pts[S];
static u64 ypow[S][S+2];
static int E; /* top degree */
static u64 *coef; static int *coff; /* coef of Z_R for every mask, offsets */
static u64 *zinv; /* zinv[mask*S + y] = 1/Z_R(y) if y not in R */
static int popc(unsigned m){ return __builtin_popcount(m); }

typedef struct { u64 *v; int *cnt; int n, cap, d; } HSet; /* list of normalized vectors of length d+1 */

static void hs_init(HSet *h, int d){ h->n=0; h->cap=0; h->v=NULL; h->cnt=NULL; h->d=d; }
static void hs_free(HSet *h){ free(h->v); free(h->cnt); h->v=NULL; h->cnt=NULL; h->n=h->cap=0; }

/* simple dedup with a hash table built per Omega */
#define HT_BITS 16
typedef struct { int *slot; int size; } HT;
static u64 vhash(const u64 *v, int len){ u64 h=1469598103934665603ULL; for(int i=0;i<len;i++){ h^=v[i]; h*=1099511628211ULL; h^=h>>29;} return h; }

static void normalize(u64 *v, int len){ int i=0; while(i<len && v[i]==0) i++; if(i==len) return; u64 iv=invm(v[i]); for(int j=i;j<len;j++) v[j]=mulm(v[j],iv); }

static void hs_add(HSet *h, HT *ht, const u64 *vec, int count){
  int len=h->d+1;
  u64 hh=vhash(vec,len);
  int mask=ht->size-1; int pos=(int)(hh & mask);
  while(ht->slot[pos]>=0){
    int idx=ht->slot[pos];
    if(memcmp(h->v+(size_t)idx*len, vec, sizeof(u64)*len)==0){ if(count>h->cnt[idx]) h->cnt[idx]=count; return; }
    pos=(pos+1)&mask;
  }
  if(h->n==h->cap){ h->cap=h->cap? h->cap*2: 64; h->v=realloc(h->v,sizeof(u64)*(size_t)h->cap*len); h->cnt=realloc(h->cnt,sizeof(int)*h->cap); }
  memcpy(h->v+(size_t)h->n*len, vec, sizeof(u64)*len); h->cnt[h->n]=count; ht->slot[pos]=h->n; h->n++;
  if(h->n*2 > ht->size){ /* grow */
    int ns=ht->size*2; int *sl=malloc(sizeof(int)*ns); for(int i=0;i<ns;i++) sl[i]=-1;
    for(int i=0;i<h->n;i++){ u64 g=vhash(h->v+(size_t)i*len,len); int p2=(int)(g&(ns-1)); while(sl[p2]>=0) p2=(p2+1)&(ns-1); sl[p2]=i; }
    free(ht->slot); ht->slot=sl; ht->size=ns;
  }
}

static long long binom(int n,int k){ if(k<0||k>n) return 0; long long r=1; for(int i=1;i<=k;i++){ r=r*(n-k+i)/i; } return r; }

static int cmpu64(const void*a,const void*b){ u64 x=*(const u64*)a,y=*(const u64*)b; return x<y?-1:x>y; }


static long long pencil_flags=0;
/* degenerate at level d on Omega: exists W subset Omega, |W| = d-1, with H(Z_W) = H(X Z_W) = 0 */
static int degenerate(const u64 *H, int d, const int *elems, int m){
  int w=d-1; if(w<0) return 0;
  if(w==0){ /* W empty: H(1)=H(X)=0 */ return (H[0]==0 && H[1]==0); }
  int idx[S]; for(int i=0;i<w;i++) idx[i]=i;
  while(1){ unsigned mm=0; for(int i=0;i<w;i++) mm|=1u<<elems[idx[i]]; u64 *cf=coef+coff[mm];
    u64 a=0,b=0; for(int i=0;i<=w;i++){ a=addm(a,mulm(H[i],cf[i])); b=addm(b,mulm(H[i+1],cf[i])); }
    if(a==0 && b==0) return 1;
    int i=w-1; while(i>=0 && idx[i]==m-w+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<w;j++) idx[j]=idx[j-1]+1; }
  return 0;
}
static void filter_degenerate(HSet *h, const int *elems, int m){
  int len=h->d+1, k=0;
  for(int i=0;i<h->n;i++){ if(!degenerate(h->v+(size_t)i*len,h->d,elems,m)){ if(k!=i){ memmove(h->v+(size_t)k*len,h->v+(size_t)i*len,sizeof(u64)*len); h->cnt[k]=h->cnt[i]; } k++; } }
  h->n=k;
}

/* exact unforced count of H at degree d on Omega (elems[0..m)): total members minus those containing
   the minimal evaluation support W of H when H is degenerate (|W| <= d-1). Returns -1 if H==0. */
static int unforced_count(const u64 *H, int d, const int *elems, int m, int *isdeg){
  /* total */
  int idx[S]; int total=0;
  for(int i=0;i<d;i++) idx[i]=i;
  while(1){ unsigned mm=0; for(int i=0;i<d;i++) mm|=1u<<elems[idx[i]]; u64 *cf=coef+coff[mm]; u64 a=0; for(int i=0;i<=d;i++) a=addm(a,mulm(H[i],cf[i])); if(a==0) total++;
    int i=d-1; while(i>=0 && idx[i]==m-d+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<d;j++) idx[j]=idx[j-1]+1; }
  /* degeneracy: find W0 of size d-1 with H(Z_W0)=H(X Z_W0)=0 */
  *isdeg=0; int w=d-1;
  if(w==0){ if(H[0]==0 && H[1]==0) return -1; return total; }
  unsigned W0=0; int found=0;
  for(int i=0;i<w;i++) idx[i]=i;
  while(1){ unsigned mm=0; for(int i=0;i<w;i++) mm|=1u<<elems[idx[i]]; u64 *cf=coef+coff[mm];
    u64 a=0,b=0; for(int i=0;i<=w;i++){ a=addm(a,mulm(H[i],cf[i])); b=addm(b,mulm(H[i+1],cf[i])); }
    if(a==0 && b==0){ W0=mm; found=1; break; }
    int i=w-1; while(i>=0 && idx[i]==m-w+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<w;j++) idx[j]=idx[j-1]+1; }
  if(!found) return total;
  *isdeg=1;
  /* minimal support W subset W0: x in W iff H not in span(ev_{W0\x}), i.e. H does not vanish on Z_{W0\x} F[X]_{<=2} */
  unsigned W=0;
  for(int j=0;j<S;j++) if(W0>>j&1){ unsigned mm=W0&~(1u<<j); u64 *cf=coef+coff[mm]; int dd=popc(mm); int zero=1;
     for(int sh=0; sh<=2 && zero; sh++){ if(dd+sh>d) break; u64 a=0; for(int i=0;i<=dd;i++) a=addm(a,mulm(H[i+sh],cf[i])); if(a) zero=0; }
     if(!zero) W|=1u<<j; }
  int wsz=popc(W);
  long long forced=binom(m-wsz,d-wsz);
  return total-(int)forced;
}
static void recount(HSet *h, const int *elems, int m, int rho){
  int len=h->d+1, k=0;
  for(int i=0;i<h->n;i++){ int dg; int u=unforced_count(h->v+(size_t)i*len,h->d,elems,m,&dg);
    if(u>=rho){ if(k!=i) memmove(h->v+(size_t)k*len,h->v+(size_t)i*len,sizeof(u64)*len); h->cnt[k]=u; k++; } }
  h->n=k;
}

/* compute rich set for Omega at degree d from rich sets of Omega\y at degree d-1 */
static HSet **level_prev, **level_cur;
static int thr[S+2];

static void compute(unsigned omega, int d, HSet *out){
  int elems[S], m=0; for(int j=0;j<S;j++) if(omega>>j&1) elems[m++]=j;
  hs_init(out,d);
  HT ht; ht.size=1<<6; ht.slot=malloc(sizeof(int)*ht.size); for(int i=0;i<ht.size;i++) ht.slot[i]=-1;
  int rho=thr[d];
  u64 vec[S+2];
  if(d==1){
    if(rho<=1) for(int a=0;a<m;a++){ int x=elems[a]; vec[0]=1; vec[1]=pts[x]; hs_add(out,&ht,vec,1); }
    free(ht.slot); return;
  }
  /* enumerate d-subsets of Omega\y lists */
  for(int a=0;a<m;a++){
    int y=elems[a]; unsigned sub=omega&~(1u<<y);
    HSet *hp=level_prev[sub]; if(!hp || hp->n==0) continue;
    int others[S], mo=0; for(int b=0;b<m;b++) if(b!=a) others[mo++]=elems[b];
    /* list masks of d-subsets of others */
    int nR=(int)binom(mo,d);
    unsigned *Rm=malloc(sizeof(unsigned)*nR); int idx[S]; for(int i=0;i<d;i++) idx[i]=i; int c=0;
    while(1){ unsigned mm=0; for(int i=0;i<d;i++) mm|=1u<<others[idx[i]]; Rm[c++]=mm;
      int i=d-1; while(i>=0 && idx[i]==mo-d+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<d;j++) idx[j]=idx[j-1]+1; }
    u64 *lam=malloc(sizeof(u64)*nR);
    u64 pp[S+2];
    for(int hidx=0; hidx<hp->n; hidx++){
      u64 *psi1=hp->v+(size_t)hidx*d; int c1=hp->cnt[hidx];
      if(c1>=rho) pencil_flags++;
      pp[0]=0; for(int j=1;j<=d;j++){ u64 acc=0; for(int i=0;i<j;i++) acc=addm(acc,mulm(psi1[i],ypow[y][j-1-i])); pp[j]=acc; }
      for(int r=0;r<nR;r++){ unsigned mm=Rm[r]; u64 *cf=coef+coff[mm]; u64 acc=0; for(int i=1;i<=d;i++) acc=addm(acc,mulm(pp[i],cf[i])); lam[r]= (P - mulm(acc, zinv[(size_t)mm*S+y]))%P; }
      qsort(lam,nR,sizeof(u64),cmpu64);
      int r=0; while(r<nR){ int q=r; while(q<nR && lam[q]==lam[r]) q++; int tot=c1+(q-r);
        if(tot>=rho){ for(int i=0;i<=d;i++) vec[i]=addm(pp[i],mulm(lam[r],ypow[y][i])); normalize(vec,d+1); hs_add(out,&ht,vec,tot); }
        r=q; }
    }
    free(lam); free(Rm);
  }
  free(ht.slot);
  recount(out, elems, m, rho);
}

/* true list: distinct minimal supports T (|T|<=E) with Phi(X^j Z_T)=0 for j< N-|T| */
static int true_list(const u64 *phi, int *minsz){
  int N=E+1; static unsigned char good[1<<S];
  for(unsigned mm=0; mm<(1u<<S); mm++){
    int d=popc(mm); good[mm]=0; if(d>E) continue; u64 *cf=coef+coff[mm]; int ok=1;
    for(int j=0;j<N-d && ok;j++){ u64 acc=0; for(int i=0;i<=d;i++) acc=addm(acc,mulm(phi[i+j],cf[i])); if(acc) ok=0; }
    good[mm]=ok;
  }
  int L=0; int mn=99, mx=0;
  for(unsigned mm=0; mm<(1u<<S); mm++) if(good[mm]){ int minimal=1; for(int j=0;j<S;j++) if(mm>>j&1){ if(good[mm&~(1u<<j)]){minimal=0;break;} } if(minimal){ L++; int d=popc(mm); if(d<mn) mn=d; if(d>mx) mx=d; } }
  minsz[0]=mn; minsz[1]=mx; return L;
}

int main(int argc, char **argv){
  if(argc<4){ fprintf(stderr,"usage: richc e rho_top p\n"); return 1; }
  E=atoi(argv[1]); int rho_top=atoi(argv[2]); P=strtoull(argv[3],NULL,10);
  /* element of order 16 */
  u64 g=2, z; while(1){ z=powm(g,(P-1)/S); if(powm(z,S/2)!=1) break; g++; }
  for(int j=0;j<S;j++) pts[j]=powm(z,j);
  for(int y=0;y<S;y++) for(int i=0;i<=S+1;i++) ypow[y][i]=powm(pts[y],i);
  /* coefficients */
  coff=malloc(sizeof(int)*(1<<S)); size_t tot=0; for(unsigned mm=0;mm<(1u<<S);mm++){ coff[mm]=(int)tot; tot+=popc(mm)+1; }
  coef=malloc(sizeof(u64)*tot);
  for(unsigned mm=0;mm<(1u<<S);mm++){ u64 *c=coef+coff[mm]; int d=0; c[0]=1; for(int j=0;j<S;j++) if(mm>>j&1){ /* multiply by (X - pts[j]) */ c[d+1]=c[d]; for(int i=d;i>=1;i--) c[i]=subm(c[i-1],mulm(pts[j],c[i])); c[0]=subm(0,mulm(pts[j],c[0])); d++; } }
  zinv=malloc(sizeof(u64)*(size_t)(1<<S)*S);
  for(unsigned mm=0;mm<(1u<<S);mm++){ int d=popc(mm); u64 *c=coef+coff[mm]; for(int y=0;y<S;y++){ if(mm>>y&1){ zinv[(size_t)mm*S+y]=0; continue;} u64 acc=0; for(int i=d;i>=0;i--) acc=addm(mulm(acc,pts[y]),c[i]); zinv[(size_t)mm*S+y]=invm(acc);} }
  /* thresholds */
  thr[E]=rho_top; for(int d=E; d>1; d--){ int om=S-(E-d); thr[d-1]=(d*thr[d]+om-1)/om; }
  fprintf(stderr,"thresholds:"); for(int d=1;d<=E;d++) fprintf(stderr," %d:%d",d,thr[d]); fprintf(stderr,"\n");
  level_prev=calloc(1<<S,sizeof(HSet*)); level_cur=calloc(1<<S,sizeof(HSet*));
  for(int d=1; d<E; d++){
    int msize=S-(E-d); long long tot_h=0; int nom=0;
    for(unsigned om=0; om<(1u<<S); om++){ if(om&1) continue; if(popc(om)!=msize) continue; HSet *h=malloc(sizeof(HSet)); compute(om,d,h); level_cur[om]=h; tot_h+=h->n; nom++; }
    fprintf(stderr,"level %d (|Omega|=%d): %d sets, %lld rich (unforced) hyperplanes, pencil flags so far %lld\n",d,msize,nom,tot_h,pencil_flags);
    for(unsigned om=0; om<(1u<<S); om++) if(level_prev[om]){ hs_free(level_prev[om]); free(level_prev[om]); level_prev[om]=NULL; }
    HSet **t=level_prev; level_prev=level_cur; level_cur=t;
  }
  /* top level: Omega = all, y = 0 only */
  int d=E; unsigned full=(1u<<S)-1; HSet top; hs_init(&top,d);
  HT ht; ht.size=64; ht.slot=malloc(sizeof(int)*64); for(int i=0;i<64;i++) ht.slot[i]=-1;
  u64 vec[S+2];
  {
    int y=0; unsigned sub=full&~1u; HSet *hp=level_prev[sub];
    int others[S], mo=0; for(int b=1;b<S;b++) others[mo++]=b;
    int nR=(int)binom(mo,d); unsigned *Rm=malloc(sizeof(unsigned)*nR); int idx[S]; for(int i=0;i<d;i++) idx[i]=i; int c=0;
    while(1){ unsigned mm=0; for(int i=0;i<d;i++) mm|=1u<<others[idx[i]]; Rm[c++]=mm; int i=d-1; while(i>=0 && idx[i]==mo-d+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<d;j++) idx[j]=idx[j-1]+1; }
    u64 *lam=malloc(sizeof(u64)*nR); u64 pp[S+2];
    for(int hidx=0; hp && hidx<hp->n; hidx++){
      u64 *psi1=hp->v+(size_t)hidx*d; int c1=hp->cnt[hidx];
      if(c1>=rho_top) pencil_flags++;
      pp[0]=0; for(int j=1;j<=d;j++){ u64 acc=0; for(int i=0;i<j;i++) acc=addm(acc,mulm(psi1[i],ypow[y][j-1-i])); pp[j]=acc; }
      for(int r=0;r<nR;r++){ unsigned mm=Rm[r]; u64 *cf=coef+coff[mm]; u64 acc=0; for(int i=1;i<=d;i++) acc=addm(acc,mulm(pp[i],cf[i])); lam[r]=(P-mulm(acc,zinv[(size_t)mm*S+y]))%P; }
      qsort(lam,nR,sizeof(u64),cmpu64);
      int r=0; while(r<nR){ int q=r; while(q<nR && lam[q]==lam[r]) q++; int tt=c1+(q-r);
        if(tt>=rho_top){ for(int i=0;i<=d;i++) vec[i]=addm(pp[i],mulm(lam[r],ypow[y][i])); normalize(vec,d+1); hs_add(&top,&ht,vec,tt); }
        r=q; }
    }
  }
  { int el[S]; for(int j=0;j<S;j++) el[j]=j; recount(&top, el, S, rho_top); }
  fprintf(stderr,"top: %d rich hyperplanes with UNFORCED count >= %d; rich-pencil flags %lld\n", top.n, rho_top, pencil_flags);
  int best=0; int hist[1<<12]; memset(hist,0,sizeof(hist));
  for(int i=0;i<top.n;i++){ int mz[2]; int L=true_list(top.v+(size_t)i*(d+1), mz); if(L>best) best=L;
    int nz=0; for(int j=0;j<=d;j++) if(top.v[(size_t)i*(d+1)+j]) nz++;
    if(L>=rho_top-1 || i<20) { printf("raw %d list %d minsupp %d..%d nonzero-coords %d :", top.cnt[i], L, mz[0], mz[1], nz); for(int j=0;j<=d;j++) printf(" %d", top.v[(size_t)i*(d+1)+j]?1:0); printf("\n"); }
  }
  printf("MAX TRUE LIST among rich (raw >= %d): %d\n", rho_top, best);
  return 0;
}
