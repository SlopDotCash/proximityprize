/* One-anchor modes of the product class at h = 1 on mu_32, rate 1/2 (k = 16):
   among the (k+1)-subsets A of mu_32 \ {1} with prescribed exponent sum r (a product class of the centre
   x^k + c/x), the codeword value at the anchor y = 1 is determined by Z_A(1) = prod_{a in A} (1 - a).
   The members gaining agreement at the anchor are those with Z_A(1) equal to a prescribed value; the largest
   such multiplicity (the mode) is the list size of the one-anchor centre at agreement k+2 restricted to this class.
   Exact modulo p (two primes).  Usage: anchor_mode32 p r */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <errno.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 P; static inline u64 mulm(u64 a,u64 b){ return (u64)((u128)a*b%P); }
static u64 powm(u64 a,u64 e){ u64 r=1%P; a%=P; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
/* Deterministic Miller-Rabin for 64-bit integers (known base set).  The
   census is exact only modulo a prime p == 1 (mod 32): otherwise
   g**((p-1)/32) need not be a primitive 32nd root of unity and the
   printed mode is for a set that is not mu_32. */
static int is_prime(u64 n){
  if(n<2) return 0;
  for(u64 q=2;q*q<=n && q<100;q++) if(n%q==0) return n==q;
  u64 d=n-1; int s=0; while(!(d&1)){ d>>=1; s++; }
  static const u64 bases[]={2,325,9375,28178,450775,9780504,1795265022};
  u64 saved=P; P=n;
  for(size_t i=0;i<sizeof(bases)/sizeof(bases[0]);i++){
    u64 a=bases[i]%n; if(!a) continue;
    u64 x=powm(a,d); if(x==1||x==n-1) continue;
    int composite=1;
    for(int r=1;r<s;r++){ x=mulm(x,x); if(x==n-1){ composite=0; break; } }
    if(composite){ P=saved; return 0; }
  }
  P=saved; return 1;
}
#define S 32
#define K1 17
static u64 fac[S]; static int R0; static u64 *buf; static size_t nb=0, cap=0;
static void dfs(int start, int depth, int sum, u64 prod){
  if(depth==K1){ if(sum==R0){ if(nb==cap){ cap=cap?cap*2:1<<20; u64 *grown=realloc(buf,cap*sizeof(u64)); if(!grown){ fprintf(stderr,"anchor_mode32: out of memory\n"); exit(1); } buf=grown; } buf[nb++]=prod; } return; }
  if(S-start < K1-depth) return;
  for(int a=start;a<S;a++) dfs(a+1, depth+1, (sum+a)%S, mulm(prod, fac[a]));
}
static int cmp(const void*a,const void*b){ u64 x=*(const u64*)a,y=*(const u64*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  char *end;
  if(argc!=3){ fprintf(stderr,"usage: anchor_mode32 p r   (p prime, p == 1 mod 32, 0 <= r < 32)\n"); return 1; }
  for(int i=1;i<argc;i++){ int plain=argv[i][0]!=0; for(const char *q=argv[i];*q;q++) plain=plain&&*q>='0'&&*q<='9'; if(!plain){ fprintf(stderr,"usage: anchor_mode32 p r (plain decimal digits only)\n"); return 1; } }
  errno=0; P=strtoull(argv[1],&end,10);
  if(errno||end==argv[1]||*end!='\0'||argv[1][0]=='-'){ fprintf(stderr,"anchor_mode32: bad prime '%s'\n",argv[1]); return 1; }
  errno=0; long r=strtol(argv[2],&end,10);
  if(errno||end==argv[2]||*end!='\0'||r<0||r>=S){ fprintf(stderr,"anchor_mode32: r must satisfy 0 <= r < 32\n"); return 1; }
  R0=(int)r;
  if(P%S!=1||!is_prime(P)){ fprintf(stderr,"anchor_mode32: p must be a prime == 1 (mod 32); the census is exact only then\n"); return 1; }
  u64 g=2,z; while(1){ z=powm(g,(P-1)/S); if(powm(z,S)==1&&powm(z,S/2)!=1) break; g++; }
  for(int a=0;a<S;a++){ u64 x=powm(z,a); fac[a]=(1+P-x)%P; } /* 1 - zeta^a */
  dfs(1,0,0,1);  /* exclude a = 0 (the anchor y = 1) */
  qsort(buf,nb,sizeof(u64),cmp);
  size_t best=0, i=0, ndist=0; while(i<nb){ size_t j=i; while(j<nb && buf[j]==buf[i]) j++; if(j-i>best) best=j-i; ndist++; i=j; }
  /* histogram of multiplicities */
  size_t hist[64]={0}; i=0; while(i<nb){ size_t j=i; while(j<nb && buf[j]==buf[i]) j++; size_t m=j-i; hist[m<63?m:63]++; i=j; }
  printf("r=%d: class size on mu_32\\{1} = %zu, distinct anchor values %zu, max mode %zu; multiplicity histogram:", R0, nb, ndist, best);
  for(int m=1;m<64;m++) if(hist[m]) printf(" %d:%zu", m, hist[m]); printf("\n");
  return 0;
}
