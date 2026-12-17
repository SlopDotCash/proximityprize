// s16_l28_climb.c  -- lane 28 (swarm 2026-12-16): exact list profiles of RS[F_p, mu_n, k] and
// steepest-ascent search for large lists at agreement t = k + r.
//
// Lower bounds only (a search, not a proof).  Every reported word is printed so that it can be
// re-verified independently (s16_l28_analyse.py recomputes the list over a second prime).
//
// usage: s16_l28_climb n k r p restarts seed mode [slack]   (restarts < 0: evaluate words read from stdin)
//   mode 0: random words;  1: product centre + random anchors;  2: mixed (0,1, pullback seeds)
// output: one line per distinct local maximum with list size >= the best seen minus slack:
//   L <list size> W <w_0 ... w_{n-1}>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t u64; typedef uint32_t u32;
static u64 P;
static int n, k, r, t;
static u64 G[64];
static u64 invd[64][64];
static int nsub; static unsigned char *subs; // nsub x k
static u64 *laminv; // nsub x k
static u64 *Zx;     // nsub x n  (Z_K(x))

static u64 mulm(u64 a, u64 b){ return (a*b)%P; }
static u64 powm(u64 a, u64 e){ u64 r_=1; a%=P; while(e){ if(e&1) r_=mulm(r_,a); a=mulm(a,a); e>>=1;} return r_; }
static u64 invm(u64 a){ return powm(a, P-2); }

static u64 rng_s;
static u64 rnd(void){ rng_s ^= rng_s<<13; rng_s ^= rng_s>>7; rng_s ^= rng_s<<17; return rng_s; }

static void gen_subsets(void){
  // count
  long long c=1; for(int i=0;i<k;i++){ c = c*(n-i)/(i+1); }
  nsub = (int)c;
  subs = malloc((size_t)nsub*k);
  int idx[64]; for(int i=0;i<k;i++) idx[i]=i;
  int s=0;
  while(1){
    for(int i=0;i<k;i++) subs[(size_t)s*k+i]=idx[i];
    s++;
    int i=k-1; while(i>=0 && idx[i]==n-k+i) i--;
    if(i<0) break;
    idx[i]++; for(int j=i+1;j<k;j++) idx[j]=idx[j-1]+1;
  }
}

static void precompute(void){
  for(int i=0;i<n;i++) for(int j=0;j<n;j++) invd[i][j] = (i==j)?0:invm((G[i]+P-G[j])%P);
  laminv = malloc(sizeof(u64)*(size_t)nsub*k);
  Zx = malloc(sizeof(u64)*(size_t)nsub*n);
  for(int s=0;s<nsub;s++){
    unsigned char *K = subs+(size_t)s*k;
    for(int a=0;a<k;a++){
      u64 l=1; for(int b=0;b<k;b++) if(b!=a) l = mulm(l, invd[K[a]][K[b]]);
      laminv[(size_t)s*k+a]=l;
    }
    for(int x=0;x<n;x++){
      u64 z=1; for(int a=0;a<k;a++) z = mulm(z, (G[x]+P-G[K[a]])%P);
      Zx[(size_t)s*n+x]=z;
    }
  }
}

// codeword storage
typedef struct { u32 val[64]; int agree; } CW;
static CW *cws; static int ncw, capcw;

// compute all distinct codewords with agreement >= tmin; returns count, list size at t in *L
static int profile(const u64 *w, int tmin, int *L){
  ncw=0; int Lc=0;
  for(int s=0;s<nsub;s++){
    unsigned char *K = subs+(size_t)s*k;
    u64 coef[64]; for(int a=0;a<k;a++) coef[a]=mulm(w[K[a]], laminv[(size_t)s*k+a]);
    int inK[64]={0}; for(int a=0;a<k;a++) inK[K[a]]=1;
    int maxK = K[k-1];
    u64 val[64]; int ag=k; int dup=0;
    for(int x=0;x<n;x++){
      if(inK[x]){ val[x]=w[x]; continue; }
      u64 sacc=0; for(int a=0;a<k;a++) sacc = (sacc + mulm(coef[a], invd[x][K[a]]))%P;
      val[x] = mulm(sacc, Zx[(size_t)s*n+x]);
      if(val[x]==w[x]){ ag++; if(x<maxK) dup=1; }
    }
    if(dup) continue;
    if(ag>=t) Lc++;
    if(ag>=tmin){
      if(ncw==capcw){ capcw = capcw?2*capcw:1024; cws=realloc(cws,sizeof(CW)*capcw); }
      for(int x=0;x<n;x++) cws[ncw].val[x]=(u32)val[x];
      cws[ncw].agree=ag; ncw++;
    }
  }
  *L=Lc; return ncw;
}

static int cmpu32(const void*a,const void*b){ u32 x=*(u32*)a,y=*(u32*)b; return x<y?-1:x>y; }

// best single-coordinate move. returns new list size; sets *bx,*bv (bx=-1 if none)
static int best_move(const u64 *w, int curL, int *bx, u64 *bv, int allow_equal, int *neq, int *eqx, u64 *eqv){
  int L; profile(w, t-1, &L);
  int best=L; *bx=-1; *neq=0;
  static u32 cand[1<<20];
  int order[64]; for(int i=0;i<n;i++) order[i]=i;
  for(int i=n-1;i>0;i--){ int j=rnd()%(i+1); int tmp=order[i]; order[i]=order[j]; order[j]=tmp; }
  for(int oi=0;oi<n;oi++){
    int x=order[oi];
    int base=0, nc=0;
    for(int c=0;c<ncw;c++){
      int a = cws[c].agree - (cws[c].val[x]==(u32)w[x]);
      if(a>=t) base++;
      else if(a==t-1 && nc < (1<<20)) cand[nc++]=cws[c].val[x];
    }
    if(nc==0) continue;
    qsort(cand,nc,sizeof(u32),cmpu32);
    int bi=0,bc=0; for(int i=0;i<nc;){ int j=i; while(j<nc&&cand[j]==cand[i]) j++; if(j-i>bc){bc=j-i;bi=i;} i=j; }
    int val = base+bc;
    if(val>best){ best=val; *bx=x; *bv=cand[bi]; }
    else if(val==best && allow_equal && *neq<64){ eqx[*neq]=x; eqv[*neq]=cand[bi]; (*neq)++; }
  }
  return best;
}

static int climb(u64 *w, int maxsteps, int plateau){
  int L; profile(w,t,&L); int cur=L; int stall=0;
  for(int it=0; it<maxsteps; it++){
    int bx; u64 bv; int neq; int eqx[64]; u64 eqv[64];
    int val = best_move(w,cur,&bx,&bv,1,&neq,eqx,eqv);
    if(bx>=0){ w[bx]=bv; cur=val; stall=0; continue; }
    if(neq>0 && stall<plateau){ int j=rnd()%neq; w[eqx[j]]=eqv[j]; stall++; continue; }
    break;
  }
  profile(w,t,&L); return L;
}

int main(int argc, char**argv){
  if(argc<8){ fprintf(stderr,"usage\n"); return 1; }
  n=atoi(argv[1]); k=atoi(argv[2]); r=atoi(argv[3]); P=strtoull(argv[4],0,10);
  int restarts=atoi(argv[5]); rng_s = strtoull(argv[6],0,10)*2654435761ULL+12345; int mode=atoi(argv[7]);
  int slack = argc>8 ? atoi(argv[8]) : 1;
  t=k+r;
  if((P-1)%n){ fprintf(stderr,"p != 1 mod n\n"); return 1; }
  u64 z=0; for(u64 g=2;;g++){ z=powm(g,(P-1)/n); if(powm(z,n/2)!=1) break; }
  for(int i=0;i<n;i++) G[i]=powm(z,i);
  gen_subsets(); precompute();
  fprintf(stderr,"n=%d k=%d r=%d p=%llu nsub=%d zeta=%llu\n",n,k,r,(unsigned long long)P,nsub,(unsigned long long)z);
  int best=0;
  u64 w[64];
  if(restarts<0){ // evaluation mode: read words from stdin, print exact list size at t
    while(1){ int ok=1; for(int i=0;i<n;i++){ unsigned long long v; if(scanf("%llu",&v)!=1){ok=0;break;} w[i]=v%P; }
      if(!ok) break; int L; profile(w,t,&L); printf("%d\n",L);
      if(argc>6 && atoi(argv[6])==1){ // verbose: agreement sets of the members
        for(int c=0;c<ncw;c++) if(cws[c].agree>=t){ printf("A"); for(int x=0;x<n;x++) if(cws[c].val[x]==(u32)w[x]) printf(" %d",x); printf("\n"); }
      }
      fflush(stdout); }
    return 0;
  }
  for(int it=0; it<restarts; it++){
    int m = mode==2 ? (int)(rnd()%3) : mode;
    if(m==0){ for(int i=0;i<n;i++) w[i]=rnd()%P; }
    else if(m==1){ // product centre x^k + c/x, plus j random anchors
      u64 c = G[rnd()%n];
      for(int i=0;i<n;i++) w[i] = (powm(G[i],k) + mulm(c, invm(G[i])))%P;
      int j = 1 + rnd()%(r+3);
      for(int q=0;q<j;q++) w[rnd()%n] = rnd()%P;
    } else { // pullback through x^2: w(x) = x^k + c x^{-2} ... + anchors
      u64 c = G[rnd()%n];
      for(int i=0;i<n;i++) w[i] = (powm(G[i],k) + mulm(c, invm(mulm(G[i],G[i]))))%P;
      int j = rnd()%(r+3);
      for(int q=0;q<j;q++) w[rnd()%n] = rnd()%P;
    }
    int L = climb(w, 400, 30);
    if(L>=best-slack){
      if(L>best){ best=L; fprintf(stderr,"[it %d] best %d\n",it,best); }
      printf("L %d W",L); for(int i=0;i<n;i++) printf(" %llu",(unsigned long long)w[i]); printf("\n");
      fflush(stdout);
    }
  }
  fprintf(stderr,"final best %d\n",best);
  return 0;
}
