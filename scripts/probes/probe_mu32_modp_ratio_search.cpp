// Exact search modulo a fixed prime p on mu_N via additive fingerprints ell(zeta^a - zeta^b) in Z/2^64
// (discrete logarithm in the 2-Sylow subgroup of F_p^*, table from the companion Python script).
// For every dihedral-canonical T (|T| = tsz) and every pair of disjoint subsets A, C of the complement with |A|=|C|=ssz:
// L_A(x)/L_C(x) constant on T  ==>  sum_{a in A} d_j[a] = sum_{c in C} d_j[c] for all j, d_j[r] = ell(t_j - r) - ell(t_0 - r).
// Prints every pair passing all tsz-1 fingerprint equalities (to be verified exactly in F_p).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <thread>
#include <mutex>
#include <atomic>
#include <climits>
#include <fstream>
#include <string>
typedef uint64_t u64; typedef unsigned __int128 u128; static u128 MASK;
static bool parseIntArg(const char*s,int&out){ if(!*s)return false; for(const char*q=s;*q;q++) if(*q<'0'||*q>'9')return false; char*e; long v=strtol(s,&e,10); if(*e||v<INT_MIN||v>INT_MAX)return false; out=(int)v; return true; }
static bool parseU128Tok(const std::string&tok,u128&out){ if(tok.empty())return false; u128 x=0; for(char c:tok){ if(c<'0'||c>'9')return false; int d=c-'0'; if(x>((~(u128)0)-(u128)d)/10)return false; x=x*10+(u128)d; } out=x; return true; }
static int fail(const char*msg){ fprintf(stderr,"error: %s\n",msg); return 1; }
static int N,TS,SS; static u128 ell[64][64];
static u64 rotl(u64 m,int r){u64 Mk=(N==64)?~0ull:((1ull<<N)-1); r%=N; if(!r)return m; return ((m<<r)|(m>>(N-r)))&Mk;}
static u64 rev(u64 m){u64 r=0;for(int i=0;i<N;i++) if(m>>i&1) r|=1ull<<((N-i)%N);return r;}
static bool canon(u64 m){u64 v=rev(m);for(int r=0;r<N;r++){if(rotl(m,r)<m||rotl(v,r)<m)return false;}return true;}
struct E{u128 k1; u64 k2; uint32_t m; bool operator<(const E&o)const{return k1!=o.k1?k1<o.k1:(k2!=o.k2?k2<o.k2:m<o.m);}};
std::mutex mu; std::atomic<long> cnt(0),done(0);
struct W{ std::vector<E> v; int R[64],t[64],nr,nt; u128 d[16][64]; u64 T;
  void dfs(int start,int left,u128 a,u128 b,uint32_t mask){
    if(left==0){v.push_back({a&MASK,(u64)(b&MASK)^(u64)((b&MASK)>>64),mask});return;}
    for(int i=start;i<=nr-left;i++) dfs(i+1,left-1,a+d[1][i],b+d[2][i],mask|(1u<<i));
  }
  void run(u64 Tm){ T=Tm; nr=nt=0; for(int i=0;i<N;i++){ if(Tm>>i&1)t[nt++]=i; else R[nr++]=i; }
    for(int j=1;j<nt;j++)for(int r=0;r<nr;r++) d[j][r]=(ell[t[j]][R[r]]-ell[t[0]][R[r]])&MASK;
    v.clear(); dfs(0,SS,0,0,0); std::sort(v.begin(),v.end());
    for(size_t i=0;i<v.size();){ size_t j=i+1; while(j<v.size()&&v[j].k1==v[i].k1&&v[j].k2==v[i].k2)j++;
      for(size_t a=i;a<j;a++)for(size_t b=a+1;b<j;b++) if(!(v[a].m&v[b].m)){
        bool ok=true; for(int q=3;q<nt&&ok;q++){u128 s1=0,s2=0; for(int r=0;r<nr;r++){ if(v[a].m>>r&1)s1+=d[q][r]; if(v[b].m>>r&1)s2+=d[q][r]; } ok=((s1&MASK)==(s2&MASK));}
        if(ok){ cnt++; u64 A=0,C=0; for(int r=0;r<nr;r++){ if(v[a].m>>r&1)A|=1ull<<R[r]; if(v[b].m>>r&1)C|=1ull<<R[r]; }
          std::lock_guard<std::mutex> l(mu); printf("HIT T=%016llx A=%016llx C=%016llx\n",(unsigned long long)T,(unsigned long long)A,(unsigned long long)C); fflush(stdout);} }
      i=j; }
  }
};
int main(int argc,char**argv){
  if(argc!=5)return fail("usage: probe_mu32_modp_ratio_search TABLE |T| SIZE THREADS");
  int nth; if(!parseIntArg(argv[2],TS)||!parseIntArg(argv[3],SS)||!parseIntArg(argv[4],nth))return fail("usage: probe_mu32_modp_ratio_search TABLE |T| SIZE THREADS (plain decimal digits only)");
  // dfs sorts on fingerprint coordinates 1 and 2 and d has 16 rows, so |T| outside 3..16
  // reads uninitialized d[1]/d[2] or writes past d; the subset mask is 32 bits wide.
  if(TS<3||TS>16)return fail("|T| must be between 3 and 16");
  if(SS<1||SS>16)return fail("subset size must be between 1 and 16");
  if(nth<1||nth>1024)return fail("thread count must be between 1 and 1024");
  std::ifstream in(argv[1]); if(!in)return fail("cannot open table file");
  std::string tok; int eb;
  if(!(in>>tok)||!parseIntArg(tok.c_str(),N)||!(in>>tok)||!parseIntArg(tok.c_str(),eb))return fail("malformed table header");
  if(N<1||N>64)return fail("table N must be between 1 and 64");
  // eb is the 2-adic valuation of p-1: eb<=0 makes MASK 0 (every pair a hit),
  // and a negative eb is an undefined shift.
  if(eb<1||eb>128)return fail("table fingerprint width must be between 1 and 128");
  MASK=(eb>=128)?~(u128)0:(((u128)1<<eb)-1);
  if(N-TS>32)return fail("complement N-|T| exceeds the 32-bit subset mask");
  if(N-TS<2*SS)return fail("complement too small for two disjoint subsets of the requested size");
  for(int a=0;a<N;a++)for(int b=0;b<N;b++){ if(!(in>>tok)||!parseU128Tok(tok,ell[a][b]))return fail("malformed or missing table entry"); }
  if(in>>tok)return fail("trailing data after table entries");
  std::vector<u64> Ts; { std::vector<int> idx(TS); for(int i=0;i<TS;i++)idx[i]=i;
    while(true){ u64 m=0; for(int i:idx)m|=1ull<<i; if(canon(m))Ts.push_back(m);
      int i=TS-1; while(i>=1&&idx[i]==N-TS+i)i--; if(i<1)break; idx[i]++; for(int j=i+1;j<TS;j++)idx[j]=idx[j-1]+1; } }
  fprintf(stderr,"N=%d |T|=%d subset size %d canonical T: %zu\n",N,TS,SS,Ts.size());
  std::atomic<size_t> next(0); std::vector<std::thread> th;
  for(int w=0;w<nth;w++) th.emplace_back([&]{ W wk; for(;;){ size_t i=next++; if(i>=Ts.size())break; wk.run(Ts[i]); long dd=++done; if(dd%5000==0){fprintf(stderr,"progress %ld/%zu hits %ld\n",dd,Ts.size(),cnt.load());} }});
  for(auto&x:th)x.join();
  printf("DONE N=%d |T|=%d size=%d T-orbits=%zu hits=%ld\n",N,TS,SS,Ts.size(),cnt.load());
}
