/* Complete census of lists of size L in {6, 7} at agreement t (default 5) for RS[F_p, mu_16, k = 2].
   Reduction (proved in the report): if a centre has L codewords each agreeing with it on >= t points, then the number
   of "served" pairs (pairs agreeing with each other AND with the centre at their common point) is >= tL - 16.  With
   U = C(L,2) - (tL-16) unserved pairs and L - 2U >= 2 one can pick two members c_1, c_2 served with every other member;
   normalise c_1 = 0, c_2 = x - 1.  Every other member is then a candidate:
     (a) determined by its agreement points (x_1j, x_2j), x_1j != x_2j  (240 candidates), or
     (b) a pencil member s (x - 1) (agrees with c_1, c_2 only at x = 1); s is fixed by an agreement point with an
         (a)-candidate (otherwise it would need 4 singletons each and the configuration is infeasible for L >= 6, see
         report), giving <= 240*15 candidates.
   We enumerate all (L-2)-subsets of candidates whose mutual served pairs reach the needed count, and decide
   feasibility exactly (choose one agreement class per point; DFS with capacity pruning).  For each feasible
   configuration we print it; the caller recomputes the exact list.  Usage: k2_t5_census p L [t] */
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
static int T=5, L;
#define MAXC 5000
static u64 CA[MAXC], CB[MAXC]; static int NCAND=0; static int ctype[MAXC];
static signed char agr[MAXC][MAXC]; /* agreement point index in G, or -1 */
static int idx_of(u64 v){ for(int j=0;j<S;j++) if(pts[j]==v) return j; return -1; }
static u64 A[16], B[16];
static int ncls[S], clsmask[S][16], got[16], ord[S], suf[S+1];
static int dfs(int pos){
  int deficit=0; for(int i=0;i<L;i++) if(got[i]<T) deficit+=T-got[i];
  if(deficit==0) return 1;
  if(pos==S || deficit>suf[pos]) return 0;
  int x=ord[pos];
  for(int c=0;c<ncls[x];c++){ int m=clsmask[x][c]; int useful=0; for(int i=0;i<L;i++) if((m>>i&1)&&got[i]<T) useful=1; if(!useful && c>0) continue;
    for(int i=0;i<L;i++) if(m>>i&1) got[i]++; int r=dfs(pos+1); for(int i=0;i<L;i++) if(m>>i&1) got[i]--; if(r) return 1; }
  return 0;
}
static int feasible(void){
  int mxs[S];
  for(int x=0;x<S;x++){ ncls[x]=0; u64 vals[16]; for(int i=0;i<L;i++){ u64 v=addm(A[i],mulm(B[i],pts[x])); int f=-1; for(int c=0;c<ncls[x];c++) if(vals[c]==v){f=c;break;} if(f<0){ vals[ncls[x]]=v; clsmask[x][ncls[x]]=1<<i; ncls[x]++; } else clsmask[x][f]|=1<<i; }
    int mx=0; for(int c=0;c<ncls[x];c++){ int m=__builtin_popcount(clsmask[x][c]); if(m>mx) mx=m; } mxs[x]=mx;
    for(int a=0;a<ncls[x];a++) for(int b=a+1;b<ncls[x];b++) if(__builtin_popcount(clsmask[x][b])>__builtin_popcount(clsmask[x][a])){ int t=clsmask[x][a]; clsmask[x][a]=clsmask[x][b]; clsmask[x][b]=t; } }
  int tot=0; for(int x=0;x<S;x++) tot+=mxs[x]; if(tot<L*T) return 0;
  for(int x=0;x<S;x++) ord[x]=x;
  for(int a=0;a<S;a++) for(int b=a+1;b<S;b++) if(mxs[ord[b]]>mxs[ord[a]]){ int t=ord[a]; ord[a]=ord[b]; ord[b]=t; }
  suf[S]=0; for(int p=S-1;p>=0;p--) suf[p]=suf[p+1]+mxs[ord[p]];
  memset(got,0,sizeof(got)); return dfs(0);
}
static int addcand(u64 a,u64 b,int ty){
  if((a==0&&b==0) || (a==subm(0,1)&&b==1)) return -1;
  for(int i=0;i<NCAND;i++) if(CA[i]==a&&CB[i]==b) return i;
  CA[NCAND]=a; CB[NCAND]=b; ctype[NCAND]=ty; return NCAND++;
}
int main(int argc,char**argv){
  /* Same domain as k2_t5_census (see there), plus a shard
     0 <= WID < NW over first-candidate residues mod NW: NW <= 0
     divides by zero / never advances, and WID >= NW examines zero
     configurations while still printing the census summary. */
  int WID=0, NW=1;
  if(argc<3 || argc>6 || !parse_u64(argv[1],&P) || !valid_field_prime(P)
     || !parse_int(argv[2],&L) || (argc>3 && !parse_int(argv[3],&T))
     || (argc>4 && !parse_int(argv[4],&WID))
     || (argc>5 && !parse_int(argv[5],&NW))
     || (L!=6 && L!=7) || T<1 || T>16 || NW<1 || WID<0 || WID>=NW){
    fprintf(stderr,"usage: k2_t5_census_par p L [t [WID NW]]   (p prime, p = 1 mod 16, p < 2^63; L in {6,7}; 1 <= t <= 16; 0 <= WID < NW)\n");
    return 1;
  }
  { int U = L*(L-1)/2 - (T*L-16); if(U<0) U=0;
    if(L-2*U<2){
      fprintf(stderr,"k2_t5_census_par: L=%d t=%d leaves U=%d unserved pairs; the two-member normalisation needs L-2U>=2, so this census would not be complete\n",L,T,U);
      return 1;
    } }
  u64 g=2,z; while(1){ z=powm(g,(P-1)/S); if(powm(z,S/2)!=1) break; g++; }
  for(int j=0;j<S;j++) pts[j]=powm(z,j);
  /* (a) candidates */
  for(int x1=0;x1<S;x1++) for(int x2=0;x2<S;x2++) if(x1!=x2){ u64 X1=pts[x1],X2=pts[x2]; u64 b=mulm(subm(X2,1),invm(subm(X2,X1))); u64 a=subm(0,mulm(b,X1)); addcand(a,b,0); }
  int na=NCAND;
  /* (b) pencil candidates s(x-1) fixed by agreement with an (a)-candidate at x != 1 */
  for(int l=0;l<na;l++) for(int x=1;x<S;x++){ u64 X=pts[x]; u64 s=mulm(addm(CA[l],mulm(CB[l],X)),invm(subm(X,1))); if(s==0||s==1) continue; addcand(subm(0,s),s,1); }
  fprintf(stderr,"candidates: %d (a) + %d (b)\n", na, NCAND-na);
  if(WID>=NCAND){ fprintf(stderr,"k2_t5_census_par: shard WID=%d has no first candidate among %d; refusing an empty census\n",WID,NCAND); return 1; }
  /* agreement matrix */
  for(int i=0;i<NCAND;i++){ agr[i][i]=-1; for(int j=i+1;j<NCAND;j++){ u64 db=subm(CB[i],CB[j]); signed char v=-1; if(db){ u64 x=mulm(subm(CA[j],CA[i]),invm(db)); int id=idx_of(x); v=(signed char)id; } agr[i][j]=agr[j][i]=v; } }
  int U = L*(L-1)/2 - (T*L-16); if(U<0) U=0; int needpairs = (L-2)*(L-3)/2 - U; /* among candidates */
  fprintf(stderr,"L=%d t=%d: unserved pairs allowed U=%d, need >= %d served pairs among the %d candidates\n", L,T,U,needpairs,L-2);
  A[0]=0;B[0]=0;A[1]=subm(0,1);B[1]=1;
  long long nconf=0, nfeas=0; int m=L-2; int sel[16];
  /* DFS over increasing candidate indices with pruning on missing pairs */
  int missing[16]; missing[0]=0;
  int depth=0; sel[0]=-1;
  while(depth>=0){
    sel[depth]++;
    if(sel[depth]>=NCAND){ depth--; continue; }
    int c=sel[depth];
    if(depth==0 && (c%NW)!=WID) continue;
    int miss = depth? missing[depth-1] : 0;
    for(int q=0;q<depth;q++) if(agr[sel[q]][c]<0) miss++;
    if(miss>U) continue;
    missing[depth]=miss;
    if(depth==m-1){ nconf++; for(int q=0;q<m;q++){ A[2+q]=CA[sel[q]]; B[2+q]=CB[sel[q]]; }
      if(feasible()){ nfeas++; printf("FEAS"); for(int q=0;q<m;q++) printf(" %d",sel[q]); printf(" |"); for(int q=0;q<L;q++) printf(" %llu:%llu",(unsigned long long)A[q],(unsigned long long)B[q]); printf("\n"); }
      continue; }
    depth++; sel[depth]=c;
  }
  fprintf(stderr,"p=%llu L=%d t=%d: candidate configurations %lld, feasible %lld\n",(unsigned long long)P,L,T,nconf,nfeas);
  return 0;
}
