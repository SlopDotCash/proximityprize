// Copyright (c) 2026 Proximity Prize Contributors. SPDX-License-Identifier: MIT OR Apache-2.0
// Two independent integer summation orders for actual tapered source schedules.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using I = long long;
using Counts = std::array<I, 6>; // capped C,T,R; unrestricted C,T,R
using std::min;
using std::max;

I positive(I c, I d, I lo, I hi) {
  if (c <= 0) return 0;
  hi = min(hi, (c-1)/d);
  if (hi < lo) return 0;
  I n = hi-lo+1;
  return n*c-d*(lo+hi)*n/2;
}
I interval_rank(I m, I a, I q, I lo, I hi) {
  I first = min(q,a/3), second = max(first,a-2*q);
  return positive(m,4,lo,min(hi,first))
    + positive(m-2*q,2,max(lo,first+1),min(hi,second))
    + positive(m-a,1,max(lo,second+1),hi);
}
int main(int argc, char **argv) {
  if (argc != 2 || (std::string(argv[1]) != "interval" && std::string(argv[1]) != "grades" && std::string(argv[1]) != "caps")) {
    std::cerr << "usage: third_joint_tapered_count interval|grades|caps < profile\n"; return 2;
  }
  int m,v,K,nb;
  if (!(std::cin >> m >> v >> K >> nb) || m<0 || m>1000 || v<0 || v>2000 ||
      K<0 || K>700 || nb<1 || nb>128) return 2;
  std::vector<std::pair<int,int>> bands(nb);
  for (int h=0;h<nb;++h) {
    auto &[start,w] = bands[h];
    if (!(std::cin>>start>>w) || start<0 || start>v || w<0 || w>700 ||
        (h==0 && start!=0) || (h && (start<=bands[h-1].first || w>=bands[h-1].second))) return 2;
  }
  std::string trailing;
  if (std::cin>>trailing) return 2;
  if (std::string(argv[1]) == "caps") {
    // All joint ceilings 0..K at once. For a fixed jet and q=K-j-l,
    // deficit = max(a,b-2q,c-q), where a is the triangular deficit.
    // These three lines have at most two transitions; add each interval
    // to difference arrays for its slope and constant term.
    int h=0;
    for (int t=0;t<=v;++t) {
      if (h+1<nb && bands[h+1].first==t) ++h;
      int W=bands[h].second;
      std::vector<I> slope(K+3), intercept(K+3), count(K+3);
      auto add = [&](int lo,int hi,I a,I b) {
        lo=max(0,lo);hi=min(K,hi);
        if (lo<=hi) { slope[lo]+=a;slope[hi+1]-=a;intercept[lo]+=b;intercept[hi+1]-=b; }
      };
      for (int l=0;l<=min(t,W/3);++l) for (int j=0;j<=min(t-l,(W-3*l)/2);++j)
        for (int i=0;i<=min(t-j-l,W-3*l-2*j);++i) {
          int x=j+l;
          if (x>K) continue;
          int scalar=t-i-j-l,z=W-i-2*j-3*l;
          int g0=min({3*scalar,3*z,z+i+j,(6*z+3*i)/4});
          int a=max(0,m-scalar-g0), b=max(m-2*scalar,m-scalar-z), c=m-scalar-z-i/2;
          int first=b<a?-1:max(-1,min(b-c,(b-a)/2));
          int second=max(first,c-a);
          add(x,x+first,-2,b+2*x);
          add(x+first+1,x+second,-1,c+x);
          add(x+second+1,K,0,a);
          ++count[x];
        }
      I a=0,b=0,C=0;
      for (int cap=0;cap<=K;++cap) {
        a+=slope[cap];b+=intercept[cap];C+=count[cap];
        std::cout<<t<<' '<<cap<<' '<<C<<' '<<a*cap+b<<'\n';
      }
    }
    return 0;
  }
  Counts out{};
  if (std::string(argv[1]) == "interval") {
    for (int h=0;h<nb;++h) {
      int left=bands[h].first, right=h+1<nb?bands[h+1].first-1:v, W=bands[h].second;
      for (int l=0;l<=W/3;++l) for (int j=0;j<=(W-3*l)/2;++j)
        for (int i=0;i<=W-3*l-2*j;++i) {
          int x=i+j+l, lo=max(0,left-x), hi=right-x;
          if (lo>hi) continue;
          I n=hi-lo+1, moment=(I)(2*x+lo+hi)*n/2;
          int z=W-i-2*j-3*l, a0=min({3*z,z+i+j,(6*z+3*i)/4});
          out[3]+=n; out[4]+=moment; out[5]+=interval_rank(m,a0,m+W+v,lo,hi);
          if (j+l>K) continue;
          int q=K-j-l, a=min({a0,z+2*q,z+q+i/2});
          out[0]+=n; out[1]+=moment; out[2]+=interval_rank(m,a,q,lo,hi);
        }
    }
  } else {
    int h=0;
    for (int t=0;t<=v;++t) {
      if (h+1<nb && bands[h+1].first==t) ++h;
      int W=bands[h].second;
      for (int l=0;l<=min(t,W/3);++l) for (int j=0;j<=min(t-l,(W-3*l)/2);++j)
        for (int i=0;i<=min(t-j-l,W-3*l-2*j);++i) {
          int s=t-i-j-l, z=W-i-2*j-3*l;
          int g0=min({3*s,3*z,z+i+j,(6*z+3*i)/4});
          ++out[3];out[4]+=t;out[5]+=max(0,m-s-g0);
          if (j+l>K) continue;
          int q=K-j-l, g=min({g0,s+2*q,z+2*q,z+q+i/2});
          ++out[0];out[1]+=t;out[2]+=max(0,m-s-g);
        }
    }
  }
  // The input limits bound each count by 2001*701^3, and each moment/rank
  // by a further factor at most 2000. All intermediates fit signed 64 bits.
  for (unsigned i=0;i<out.size();++i) std::cout<<(i?" ":"")<<out[i];
  std::cout<<'\n';
}
