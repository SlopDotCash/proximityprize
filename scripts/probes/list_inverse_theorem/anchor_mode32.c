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
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 P; static inline u64 mulm(u64 a,u64 b){ return (u64)((u128)a*b%P); }
static u64 powm(u64 a,u64 e){ u64 r=1; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
#define S 32
#define K1 17
static u64 fac[S]; static int R0; static u64 *buf; static size_t nb=0, cap=0;
static void dfs(int start, int depth, int sum, u64 prod){
  if(depth==K1){ if(sum==R0){ if(nb==cap){ cap=cap?cap*2:1<<20; buf=realloc(buf,cap*sizeof(u64)); } buf[nb++]=prod; } return; }
  if(S-start < K1-depth) return;
  for(int a=start;a<S;a++) dfs(a+1, depth+1, (sum+a)%S, mulm(prod, fac[a]));
}
static int cmp(const void*a,const void*b){ u64 x=*(const u64*)a,y=*(const u64*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  P=strtoull(argv[1],NULL,10); R0=atoi(argv[2]);
  u64 g=2,z; while(1){ z=powm(g,(P-1)/S); if(powm(z,S/2)!=1) break; g++; }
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
