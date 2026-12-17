// SPDX-License-Identifier: MIT OR Apache-2.0
// All eight-hit decoders in the saturated noncollinear four-head sector.
// See sixteen-rich-quartets.md. The small-field screen is a separate program.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include "sixteen_cubics/field128.hpp"
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Word = array<F, 16>;
using Pair = array<F, 2>;
using Pattern = array<int, 6>;
const array<array<int, 2>, 6> edges = {{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
F sites[16], inverse_difference[16][16];
Word locator[65536], inverse_locator[65536];
int pop(int m) { return __builtin_popcount(unsigned(m)); }
vector<int> elements(int m) {
    vector<int> ans;
    for (int i=0; i<16; ++i) if (m>>i&1) ans.push_back(i);
    return ans;
}
struct Rule {
    int mask;
    array<int,4> indices;
    array<array<F,4>,16> weights;
    Word evaluate(const Word &u) const {
        Word f{};
        for (int j=0; j<16; ++j)
            for (int i=0; i<4; ++i)
                f[j]=add(f[j],mul(weights[j][i],u[indices[i]]));
        return f;
    }
};
vector<Rule> rules;
void initialize() {
    F z=power(5,(p-1)/16);
    assert(power(z,8)==p-1);
    for (int i=0; i<16; ++i) sites[i]=power(z,i);
    for (int i=0; i<16; ++i) for (int j=0; j<16; ++j) if (i!=j)
        inverse_difference[i][j]=power(sub(sites[i],sites[j]),p-2);
    for (int m=0; m<65536; ++m) {
        if (pop(m)<=3) for (int j=0; j<16; ++j) {
            locator[m][j]=inverse_locator[m][j]=1;
            for (int i:elements(m)) {
                locator[m][j]=mul(locator[m][j],sub(sites[j],sites[i]));
                inverse_locator[m][j]=mul(inverse_locator[m][j],inverse_difference[j][i]);
            }
        }
        if (pop(m)!=4) continue;
        Rule r; r.mask=m;
        auto T=elements(m);
        copy(T.begin(),T.end(),r.indices.begin());
        for (int j=0; j<16; ++j) for (int h=0; h<4; ++h) {
            F v=1;
            for (int k=0; k<4; ++k) if (k!=h)
                v=mul(v,mul(sub(sites[j],sites[T[k]]),inverse_difference[T[h]][T[k]]));
            r.weights[j][h]=v;
        }
        rules.push_back(r);
    }
    assert(rules.size()==1820);
    // Independent repeated-doubling arithmetic controls, including boundary limbs.
    uint64_t state=310231;
    auto next=[&]() { state^=state<<13; state^=state>>7; state^=state<<17; return state; };
    for (int i=0; i<4096; ++i) {
        F a=(F(next())<<64)|next(), b=(F(next())<<64)|next();
        if (a>=p) a-=p;
        if (b>=p) b-=p;
        if (i<128) { a=p-1-i; b=p-1-2*i; }
        F result=0, x=a, y=b;
        while (y) { if (y&1) result=add(result,x); x=add(x,x); y>>=1; }
        assert(mul(a,b)==result);
    }
}
F determinant(Pair a,Pair b) { return sub(mul(a[0],b[1]),mul(a[1],b[0])); }
F direction(Pair a) {
    assert(a!=Pair{});
    return a[1] ? mul(sub(0,a[0]),power(a[1],p-2)) : p;
}
// Counts actual bad projective challenges, using every four-site interpolant.
// A nonzero discrepancy ensures nonjointness on the four anchors plus a fresh site.
set<F> full_count(const Word &u,const Word &v) {
    set<F> labels;
    for (const Rule &r:rules) {
        Word a=r.evaluate(u),b=r.evaluate(v);
        vector<pair<Pair,int>> groups;
        int core=0;
        for (int j=0; j<16; ++j) {
            Pair d={sub(u[j],a[j]),sub(v[j],b[j])};
            if (d==Pair{}) { ++core; continue; }
            auto it=find_if(groups.begin(),groups.end(),[&](auto g) {
                return determinant(g.first,d)==0;
            });
            if (it==groups.end()) groups.push_back({d,1}); else ++it->second;
        }
        for (auto [d,n]:groups) if (core+n>=8) labels.insert(direction(d));
    }
    return labels;
}
using Heads = array<array<Word,2>,4>;
Heads recover(Pattern pat) {
    vector<array<F,12>> a;
    for (int e=0; e<6; ++e) for (int x:elements(pat[e])) {
        array<F,12> row{};
        auto [i,j]=edges[e];
        for (int d=0; d<4; ++d) {
            if (i) row[4*(i-1)+d]=power(sites[x],d);
            if (j) row[4*(j-1)+d]=sub(0,power(sites[x],d));
        }
        a.push_back(row);
    }
    assert(a.size()==12);
    vector<int> pivots;
    int rank=0;
    for (int c=0; c<12; ++c) {
        int s=rank;
        while (s<12 && !a[s][c]) ++s;
        if (s==12) continue;
        swap(a[s],a[rank]);
        F iv=power(a[rank][c],p-2);
        for (F &v:a[rank]) v=mul(v,iv);
        for (int i=0; i<12; ++i) if (i!=rank) {
            F scale=a[i][c];
            for (int j=0; j<12; ++j) a[i][j]=sub(a[i][j],mul(scale,a[rank][j]));
        }
        pivots.push_back(c); ++rank;
    }
    assert(rank==10);
    vector<array<F,12>> basis;
    for (int c=0; c<12; ++c)
        if (find(pivots.begin(),pivots.end(),c)==pivots.end()) {
            array<F,12> b{}; b[c]=1;
            for (int i=0; i<10; ++i) b[pivots[i]]=sub(0,a[i][c]);
            basis.push_back(b);
        }
    assert(basis.size()==2);
    Heads h{};
    for (int i=1; i<4; ++i) for (int v=0; v<2; ++v)
        for (int x=0; x<16; ++x) for (int d=0; d<4; ++d)
            h[i][v][x]=add(h[i][v][x],mul(basis[v][4*(i-1)+d],power(sites[x],d)));
    for (int e=0; e<6; ++e) {
        auto [i,j]=edges[e]; int mask=0;
        for (int x=0; x<16; ++x)
            if (h[i][0][x]==h[j][0][x] && h[i][1][x]==h[j][1][x]) mask|=1<<x;
        assert(mask==pat[e]);
    }
    return h;
}
void transverse() {
    const array<Pattern,6> patterns={{{5,2056,20480,8224,1280,32896},
        {21,8224,16384,64,32896,5376},{69,8224,4096,16,32896,17664},
        {259,1028,512,8,160,6160},{259,1028,512,32,136,12304},
        {259,16448,512,2048,8320,4120}}};
    const array<int,6> expected={22,16,16,16,18,16};
    int cases=0;
    for (int k=0; k<6; ++k) {
        auto h=recover(patterns[k]);
        array<int,16> owner; vector<int> private_sites;
        for (int x=0; x<16; ++x) {
            owner[x]=-1;
            for (int e=0; e<6; ++e) if (patterns[k][e]>>x&1) {
                assert(owner[x]==-1); owner[x]=edges[e][0];
            }
            if (owner[x]<0) private_sites.push_back(x);
        }
        assert(private_sites.size()==4);
        array<int,4> perm={0,1,2,3}; int best=0;
        do {
            ++cases;
            for (int j=0; j<4; ++j) owner[private_sites[j]]=perm[j];
            Word u{},v{};
            for (int x=0; x<16; ++x) { u[x]=h[owner[x]][0][x]; v[x]=h[owner[x]][1][x]; }
            auto labels=full_count(u,v);
            best=max(best,int(labels.size()));
        } while (next_permutation(perm.begin(),perm.end()));
        assert(best==expected[k]);
        cout<<"transverse pattern "<<k<<" maximum "<<best<<'\n';
    }
    assert(cases==144);
    cout<<"transverse assignments "<<cases<<'\n';
}
void collinear() {
    const array<array<int,3>,2> pencils={{{21,24608,32960},{69,12320,32912}}};
    int tests=0,best=0;
    for (auto pat:pencils) {
        auto [A,B,C]=pat; int mask=A|B|C,r=__builtin_ctz(unsigned(C));
        F scale=mul(locator[A][r],inverse_locator[B][r]);
        array<Word,3> h{};
        for (int x=0; x<16; ++x) { h[1][x]=locator[A][x]; h[2][x]=mul(scale,locator[B][x]); }
        for (int x:elements(C)) assert(h[1][x]==h[2][x]);
        for (int a:elements(65535^mask)) for (int b:elements(65535^mask)) if (b!=a)
            for (int c:elements(65535^mask)) if (c!=a && c!=b) {
                int U=mask|(1<<a)|(1<<b)|(1<<c);
                Word u{};
                for (int x:elements(C)) u[x]=h[1][x];
                u[a]=h[0][a]; u[b]=h[1][b]; u[c]=h[2][c];
                auto inside=elements(U),outside=elements(65535^U);
                map<Word,int> candidates;
                for (const Rule &rule:rules) if ((rule.mask&U)==rule.mask) {
                    Word f=rule.evaluate(u); int hits=0;
                    for (int x:inside) if (f[x]==u[x]) hits|=1<<x;
                    if (pop(hits)>=5) candidates[f]=hits;
                }
                for (int ii=0; ii<12; ++ii) for (int jj=ii+1; jj<12; ++jj)
                    for (int kk=jj+1; kk<12; ++kk) {
                        ++tests;
                        array<int,3>D={inside[ii],inside[jj],inside[kk]};
                        int dm=(1<<D[0])|(1<<D[1])|(1<<D[2]);
                        Word C0{};
                        for (int x=0; x<16; ++x) for (int j=0; j<3; ++j) {
                            F l=1;
                            for (int k=0; k<3; ++k) if (j!=k)
                                l=mul(l,mul(sub(sites[x],sites[D[k]]),inverse_difference[D[j]][D[k]]));
                            C0[x]=add(C0[x],mul(l,u[D[j]]));
                        }
                        set<F> labels={p}; // infinity: second row vanishes at twelve sites
                        for (int x:inside) if (!(dm>>x&1))
                            labels.insert(mul(sub(u[x],C0[x]),inverse_locator[dm][x]));
                        for (const auto &[f,hits]:candidates) {
                            int need=8-pop(hits); assert(need>0);
                            map<F,int> counts;
                            for (int x:outside)
                                ++counts[mul(sub(f[x],C0[x]),inverse_locator[dm][x])];
                            for (auto [g,n]:counts) if (n>=need) labels.insert(g);
                        }
                        best=max(best,int(labels.size()));
                        // Independently test the optimized list algorithm on a regular sample.
                        if (tests%4096==1) {
                            Word allu=u,v{};
                            for (int x:outside) { allu[x]=C0[x]; v[x]=locator[dm][x]; }
                            assert(full_count(allu,v)==labels);
                        }
                    }
            }
    }
    assert(tests==92400 && best==22);
    cout<<"one collinear triple assignments "<<tests<<" maximum "<<best<<'\n';
}
int main() {
    initialize();
    transverse();
    collinear();
}
