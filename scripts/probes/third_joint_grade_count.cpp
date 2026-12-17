// Copyright (c) 2026 Proximity Prize Contributors. SPDX-License-Identifier: MIT OR Apache-2.0
// Exact grade enumeration. All published inputs are independently replayed in Python.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <tuple>
using namespace std;
int main(int argc, char **argv) {
  if (argc != 8) { cerr << "usage: m V W K J u b\n"; return 2; }
  int p[7];
  for (int z=0; z<7; ++z) {
    char *end; long n=strtol(argv[z+1], &end, 10);
    if (*end || n<0 || n>5000) { cerr << "integer outside [0,5000]\n"; return 2; }
    p[z]=n;
  }
  const auto [m,V,Wmax,K,J,u,b] =
    tuple{p[0],p[1],p[2],p[3],p[4],p[5],p[6]};
  if (b==0 || J<u*V || Wmax>500 || V>2000 || m>1000) {
    cerr << "unsupported finite enumeration range\n"; return 2;
  }
  for (int t=0;t<=V;++t) {
    const int W=min(Wmax,(J-u*t)/b);
    long long C=0,R=0,Ctri=0,Rtri=0;
    for(int l=0;l<=min(t,W/3);++l)
      for(int j=0;j<=min(t-l,(W-3*l)/2);++j)
        for(int i=0;i<=min(t-j-l,W-3*l-2*j);++i) {
          const int s=t-i-j-l,z=W-i-2*j-3*l;
          const int g0=min({3*s,3*z,z+i+j,(6*z+3*i)/4});
          ++Ctri; Rtri+=max(0,m-s-g0);
          if(j+l>K) continue;
          const int q=K-j-l,g=min({g0,s+2*q,z+2*q,z+q+i/2});
          ++C; R+=max(0,m-s-g);
        }
    cout << t << ' ' << W << ' ' << C << ' ' << R << ' ' << Ctri << ' ' << Rtri << '\n';
  }
}
