/* mu_16, k = 2 (rate 1/8), agreement t = 5 (r = 3): can a received word have 5 codewords at agreement >= 5?
   Codewords are lines c_i(x) = a_i + b_i x.  Two distinct codewords agree at exactly one x (x_ij = -(a_i-a_j)/(b_i-b_j))
   or nowhere (b_i = b_j).  If 5 codewords each agree with w on >= 5 of the 16 points, then counting incidences
   (sum over x of the size of the chosen agreement class) gives sum_x (|S_x|-1) >= 25 - 16 = 9, so at least 9 of the 10
   pairs have x_ij in mu_16, and we may label so that all pairs (1,j), (2,j) do.  Normalise c_1 = 0, c_2 = x - 1
   (translation by a codeword, scaling, rotation x -> zeta x).  Then c_j (j=3,4,5) is fixed by (x_1j, x_2j) when
   x_1j != x_2j, and lies on the pencil c = s (x - 1) when x_1j = x_2j = 1 (all three agree at x = 1); in that case s is
   fixed by one further agreement point x_jl in mu_16 with a non-pencil codeword l, or by x_jl with another pencil member
   impossible (two pencil members agree only at 1).  For every resulting 5-tuple we compute the exact maximum, over w,
   of the number of codewords reaching >= 5 agreements (exhaustive choice of one agreement class per point), and
   record the best.  Exact arithmetic modulo p.  Usage: k2_five p */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 P;
static inline u64 mulm(u64 a,u64 b){ return (u64)((u128)a*b%P); }
static inline u64 addm(u64 a,u64 b){ u64 c=a+b; return c>=P?c-P:c; }
static inline u64 subm(u64 a,u64 b){ return a>=b?a-b:a+P-b; }
static u64 powm(u64 a,u64 e){ u64 r=1; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
static u64 invm(u64 a){ return powm(a,P-2); }

/* Argument validation: the census below is exact arithmetic in F_p over
   mu_16, so p must be prime, 1 mod 16 (else mu_16 does not exist in F_p
   and (p-1)/16 truncates to a smaller-order point set), and < 2^63
   (addm/subm form a+b / a+P-b in u64).  Primality is deterministic
   Miller-Rabin for 64-bit inputs, so the documented 61/62-bit primes
   are checked exactly, not by trial division. */
static int parse_u64(const char *s, u64 *out){
  if(!*s) return 0;
  u64 v = 0;
  for(const char *q = s; *q; q++){
    if(*q < '0' || *q > '9') return 0;
    unsigned d = (unsigned)(*q - '0');
    if(v > (~0ULL - d) / 10) return 0;
    v = v * 10 + d;
  }
  *out = v; return 1;
}
static int parse_int(const char *s, int *out){
  int neg = 0;
  if(*s == '-'){ neg = 1; s++; }
  u64 v;
  if(!parse_u64(s, &v) || v > 2147483648ULL) return 0;
  if(!neg && v > 2147483647ULL) return 0;
  *out = neg ? (int)(-(long long)v) : (int)v;
  return 1;
}
static u64 powmod_u64(u64 a, u64 e, u64 mod){
  u64 r = 1 % mod; a %= mod;
  while(e){ if(e & 1) r = (u64)((u128)r * a % mod); a = (u64)((u128)a * a % mod); e >>= 1; }
  return r;
}
static int is_prime_u64(u64 n){
  if(n < 2) return 0;
  static const u64 small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
  for(unsigned i = 0; i < sizeof(small)/sizeof(small[0]); i++){
    if(n % small[i] == 0) return n == small[i];
  }
  u64 d = n - 1; int s = 0;
  while(!(d & 1)){ d >>= 1; s++; }
  /* deterministic base set for n < 2^64 */
  static const u64 bases[] = {2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL};
  for(unsigned i = 0; i < sizeof(bases)/sizeof(bases[0]); i++){
    u64 a = bases[i] % n;
    if(a == 0) continue;
    u64 x = powmod_u64(a, d, n);
    if(x == 1 || x == n - 1) continue;
    int composite = 1;
    for(int r = 1; r < s; r++){
      x = (u64)((u128)x * x % n);
      if(x == n - 1){ composite = 0; break; }
    }
    if(composite) return 0;
  }
  return 1;
}
static int valid_field_prime(u64 p){
  return p < (1ULL << 63) && p % 16 == 1 && is_prime_u64(p);
}
#define S 16
static u64 pts[S];
static int idx_of(u64 v){ for(int j=0;j<S;j++) if(pts[j]==v) return j; return -1; }

static int L; static u64 A[8], B[8];
static int best_cnt=0; static long long configs=0, hits=0;

/* given codewords, decide max number of codewords that can reach >= T agreements: exhaustive over class choices */
#define T 5
static int cls[S][8]; static int ncls[S]; static int clsmask[S][8];
static int demand_ok(void){
  /* DFS over points choosing one class each; prune when impossible */
  int need[8]; for(int i=0;i<L;i++) need[i]=T;
  /* order points by number of classes */
  int stack_choice[S];
  /* simple recursive lambda via explicit recursion */
  return 0;
}
static int got[8]; static int ord[S]; static int suf[S+1];
static int dfs(int pos){
  int deficit=0; for(int i=0;i<L;i++) if(got[i]<T) deficit+=T-got[i];
  if(deficit==0) return 1;
  if(pos==S || deficit>suf[pos]) return 0;
  int x=ord[pos];
  for(int c=0;c<ncls[x];c++){ int m=clsmask[x][c]; int useful=0; for(int i=0;i<L;i++) if((m>>i&1) && got[i]<T) useful=1;
    if(!useful && c>0) continue;
    for(int i=0;i<L;i++) if(m>>i&1) got[i]++;
    int r=dfs(pos+1); for(int i=0;i<L;i++) if(m>>i&1) got[i]--; if(r) return 1; }
  return 0;
}
static int feasible(void){
  int mxs[S];
  for(int x=0;x<S;x++){ ncls[x]=0; u64 vals[8]; for(int i=0;i<L;i++){ u64 v=addm(A[i],mulm(B[i],pts[x])); int f=-1; for(int c=0;c<ncls[x];c++) if(vals[c]==v){ f=c; break; } if(f<0){ vals[ncls[x]]=v; clsmask[x][ncls[x]]=1<<i; ncls[x]++; } else clsmask[x][f]|=1<<i; }
    int mx=0; for(int c=0;c<ncls[x];c++){ int m=__builtin_popcount(clsmask[x][c]); if(m>mx) mx=m; } mxs[x]=mx;
    /* sort classes of x by size descending */
    for(int a=0;a<ncls[x];a++) for(int b=a+1;b<ncls[x];b++) if(__builtin_popcount(clsmask[x][b])>__builtin_popcount(clsmask[x][a])){ int t=clsmask[x][a]; clsmask[x][a]=clsmask[x][b]; clsmask[x][b]=t; } }
  int tot=0; for(int x=0;x<S;x++) tot+=mxs[x];
  if(tot < L*T) return 0;
  for(int x=0;x<S;x++) ord[x]=x;
  for(int a=0;a<S;a++) for(int b=a+1;b<S;b++) if(mxs[ord[b]]>mxs[ord[a]]){ int t=ord[a]; ord[a]=ord[b]; ord[b]=t; }
  suf[S]=0; for(int p=S-1;p>=0;p--) suf[p]=suf[p+1]+mxs[ord[p]];
  memset(got,0,sizeof(got)); return dfs(0);
}
static int distinct(void){ for(int i=0;i<L;i++) for(int j=i+1;j<L;j++) if(A[i]==A[j]&&B[i]==B[j]) return 0; return 1; }
static int CUR[3]; static int CUROPT=-1;
static void report(void){ hits++; printf("CFG %d %d %d %d\n", CUR[0],CUR[1],CUR[2],CUROPT); if(0){ printf("FOUND 5-list configuration:"); for(int i=0;i<L;i++) printf(" (%llu,%llu)",(unsigned long long)A[i],(unsigned long long)B[i]); printf("\n"); } }

int main(int argc,char**argv){
  /* optional shard: this worker takes c3 = wid, wid+W, ... over the
     NC = 241 choices below; an out-of-range shard would examine zero
     (or, for W <= 0, infinitely many) configurations and still print
     the exhaustive-looking summary line */
  int W=1, wid=0;
  if(argc<2 || argc>4 || !parse_u64(argv[1],&P) || !valid_field_prime(P)
     || (argc>2 && !parse_int(argv[2],&wid))
     || (argc>3 && !parse_int(argv[3],&W))
     || W<1 || wid<0 || wid>=W || wid>=241){
    fprintf(stderr,"usage: k2_five3 p [wid W]   (p prime, p = 1 mod 16, p < 2^63; 0 <= wid < W, wid < 241)\n");
    return 1;
  }
  u64 g=2,z; while(1){ z=powm(g,(P-1)/S); if(powm(z,S/2)!=1) break; g++; }
  for(int j=0;j<S;j++) pts[j]=powm(z,j);
  L=5; A[0]=0; B[0]=0; A[1]=subm(0,pts[0]); B[1]=1; /* c_2 = x - 1 */
  /* each of codewords 3,4,5: either determined by (x1j,x2j), x1j != x2j, or on the pencil s(x-1) */
  /* enumerate determined choices: 16*15 = 240 each; pencil option index 240 */
  int NC=241;
  /* W, wid validated at entry */
  for(int c3=wid;c3<NC;c3+=W) for(int c4=c3;c4<NC;c4++) for(int c5=c4;c5<NC;c5++){
    int ch[3]={c3,c4,c5}; int pen[3]; int okk=1; CUR[0]=c3; CUR[1]=c4; CUR[2]=c5; CUROPT=-1;
    for(int q=0;q<3;q++){ int c=ch[q]; if(c==240){ pen[q]=1; continue; } pen[q]=0;
      int x1=c/15, r=c%15; int x2 = r>=x1? r+1 : r; /* x2 != x1 */
      /* c_j(x1)=0 , c_j(x2)=x2-1 :  b=(x2-1)/(x2-x1), a=-b x1 */
      u64 X1=pts[x1], X2=pts[x2]; u64 den=subm(X2,X1); u64 b=mulm(subm(X2,1),invm(den)); u64 a=subm(0,mulm(b,X1));
      A[2+q]=a; B[2+q]=b; }
    int np=pen[0]+pen[1]+pen[2];
    if(np==0){ configs++; if(distinct() && feasible()) report(); continue; }
    /* pencil members: s(x-1).  Fix each pencil member's s by an agreement point with a determined member,
       or leave the configuration (a pencil member with no further agreement has only the 3 agreements at x=1? it
       agrees with c_1, c_2 only at x = 1, so it needs 4 more agreement points from its other partners or singles). */
    /* enumerate for each pencil member: partner l (determined, non-pencil) and agreement point x in mu_16 */
    int pq[3], npq=0; for(int q=0;q<3;q++) if(pen[q]) pq[npq++]=q;
    int det[3], nd=0; for(int q=0;q<3;q++) if(!pen[q]) det[nd++]=q;
    /* options per pencil member: (partner among determined, point) or 'free' (s generic: then it has agreements only at x=1
       with c1,c2 and possibly with other pencil members (also only at 1) -> it must get 4 singles; handled by generic s) */
    int nopt = nd*S + 1;
    int tot=1; for(int q=0;q<npq;q++) tot*=nopt;
    for(int o=0;o<tot;o++){ int oo=o; int bad=0; CUROPT=o;
      for(int q=0;q<npq;q++){ int op=oo%nopt; oo/=nopt; int j=2+pq[q];
        if(op==nd*S){ /* generic s: choose a pseudo-random s (generic) */ u64 s=(1234567+q*7919)%P; A[j]=subm(0,s); B[j]=s; continue; }
        int l=2+det[op/S]; int xx=op%S; u64 X=pts[xx];
        /* s(X-1) = A[l]+B[l] X  -> s = (A[l]+B[l]X)/(X-1), need X != 1 */
        if(xx==0){ bad=1; break; }
        u64 s=mulm(addm(A[l],mulm(B[l],X)),invm(subm(X,1))); A[j]=subm(0,s); B[j]=s; }
      if(bad) continue; configs++;
      if(distinct() && feasible()) report(); }
  }
  printf("p=%llu: configurations examined %lld, 5-list configurations found %lld\n",(unsigned long long)P,configs,hits);
  return 0;
}
