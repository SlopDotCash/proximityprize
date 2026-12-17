// Lane 22: independent brute-force check of L(e) for RS[F_p, mu_n, k]:
// enumerate every vector of weight <= e, bucket by syndrome in F_p^N, take the largest bucket.
// Usage: brute n k e p     (p^N must fit in memory)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static u64 P; static int n,K,N,e; static vector<u64> root; static vector<unsigned char> cnt; static vector<u64> pwN;
static u64 pw(u64 a,u64 x){u64 r=1;while(x){if(x&1)r=r*a%P;a=a*a%P;x>>=1;}return r;}
static void rec(int pos,int w,vector<u64>&sig){
  u64 id=0; for(int j=0;j<N;j++) id+=sig[j]*pwN[j]; if(cnt[id]<255) cnt[id]++;
  if(w==e) return;
  for(int i=pos;i<n;i++) for(u64 a=1;a<P;a++){
    vector<u64> s2(sig); u64 x=root[i], xp=x; for(int j=0;j<N;j++){ s2[j]=(s2[j]+a*xp)%P; xp=xp*x%P; }
    rec(i+1,w+1,s2);
  }
}
int main(int c,char**v){ n=atoi(v[1]);K=atoi(v[2]);e=atoi(v[3]);P=atoll(v[4]);N=n-K;
  u64 g=0; for(u64 x=2;x<P;x++){u64 y=pw(x,(P-1)/n); if(pw(y,n/2)==P-1){g=y;break;}}
  root.assign(n,1); for(int i=1;i<n;i++) root[i]=root[i-1]*g%P;
  pwN.assign(N,1); for(int j=1;j<N;j++) pwN[j]=pwN[j-1]*P; u64 tot=pwN[N-1]*P; cnt.assign(tot,0);
  vector<u64> sig(N,0); rec(0,0,sig);
  int mx=0; for(u64 i=0;i<tot;i++) if(cnt[i]>mx) mx=cnt[i];
  printf("n=%d k=%d e=%d p=%llu  L=%d\n",n,K,e,P,mx); }
