// Enumerate cubic triangles on the punctured 16th roots.
// Store masks indexed by exponents. Exponent zero is the puncture.
// Exact census for k=7, e=5 on mu_16 without 1. See shifted-pair-specialization.md.
// Compile with C++17. No external arithmetic packages are required.
#include <array>
#include <cstdlib>
#include <limits>
#include <string>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Z = int64_t;
static bool show_supports = false;
using K = array<Z, 8>;
using Cubic = array<K, 4>;
using Triple = array<int, 3>;
using Quartet = array<int, 4>;
constexpr int ALL = 65534;

K sub(K a, const K& b) {
    for (int i=0;i<8;++i) a[i]-=b[i];
    return a;
}
K mul(const K& a, const K& b) {
    K c{};
    for (int i=0;i<8;++i) for(int j=0;j<8;++j)
        c[(i+j)&7]+=a[i]*b[j]*(i+j>=8?-1:1);
    return c;
}
K root(int i) {
    K a{};
    a[i&7]=(i<8?1:-1);
    return a;
}
Cubic locator(int bits) {
    Cubic f{};
    f[0]=root(0);
    for(int i=1;i<16;++i) if(bits>>i&1)
        for(int j=3;j>=0;--j) f[j]=sub(j?f[j-1]:K{},mul(f[j],root(i)));
    return f;
}
// Multiply by the conjugate at -T and replace T^2 by the next root.
// For each minor the l1 norm is <=72. Eight factors stay below 72^8 < 2^50.
Z norm(K a) {
    Z bound=0;
    for(Z r:a)bound+=abs(r);
    if(bound>72)abort();
    for(int d=8;d>1;d/=2) {
        K c{};
        for(int i=0;i<d;++i) for(int j=i&1;j<d;j+=2)
            c[((i+j)/2)%(d/2)]+=a[i]*a[j]*(j&1?-1:1)*(i+j>=d?-1:1);
        a=c;
    }
    return a[0];
}
Z obstruction(const Cubic& f,const Cubic& g,const Cubic& h) {
    Z v=0;
    for(int i=0;i<3;++i) {
        int j=(i+1)%3;
        K a=sub(mul(sub(g[i],f[i]),sub(h[j],f[j])),
                mul(sub(g[j],f[j]),sub(h[i],f[i])));
        v=gcd(v,norm(a));
    }
    return v;
}
int pop(int m) {return __builtin_popcount(m);}
bool valid(const Quartet& e) {
    for(int i=0;i<4;++i) for(int j=i+1;j<4;++j)
        if(pop(e[i]&e[j])>1) return false;
    return pop(e[0]|e[1]|e[2]|e[3])>=14;
}
template<class Action>
void complete(Triple t, Action accept) {
    int rest=ALL^(t[0]|t[1]|t[2]);
    for(int a=rest;a;a&=a-1) for(int b=rest;b;b&=b-1) for(int c=rest;c;c&=c-1) {
        int u=a&-a, v=b&-b, w=c&-c;
        if(u==v||v==w||u==w) continue;
        int left=rest^u^v^w;
        auto test=[&](int d){
            Quartet e={t[0]|u|v,t[1]|u|w,t[2]|v|w,d};
            if(valid(e)) accept(e);
        };
        // All three outside sites, or two outside and one private site in each class.
        for(int i=ALL^left;i;i&=i-1) for(int j=i&(i-1);j;j&=j-1)
            test(left|(i&-i)|(j&-j));
        for(int l=left;l;l&=l-1) for(int i=t[0];i;i&=i-1) for(int j=t[1];j;j&=j-1)
            for(int k=t[2];k;k&=k-1)
                test((left^(l&-l))|(i&-i)|(j&-j)|(k&-k));
    }
}

// Work directly in F_p for all remaining primes.
using U = int64_t;
struct Grid {
    int p;
    array<U,16> x;
    vector<array<U,3>> cubics;
    vector<array<U,16>> values;
    U power(U a,int e) const {
        U t=1;
        while(e) {if(e&1)t=t*a%p; a=a*a%p; e>>=1;}
        return t;
    }
    U eval(const K& a) const {
        U r=0;
        for(int i=0;i<8;++i)r=(r+x[i]*a[i])%p;
        return (r+p)%p;
    }
    Grid(int p,const vector<int>& masks,const vector<Cubic>& coeff):
        p(p),cubics(65536),values(65536) {
        U omega=0;
        for(int i=2;i<p;++i) if(power(i,(p-1)/2)==p-1) {
            omega=power(i,(p-1)/16);
            break;
        }
        if(power(omega,8)!=p-1)abort();
        for(int i=0;i<16;++i) x[i]=power(omega,i);
        for(int m:masks)for(int d=0;d<3;++d)cubics[m][d]=eval(coeff[m][d]);
        for(int m=2;m<=ALL;m+=2)if(pop(m)==6)
            for(int a=1;a<16;++a){
                U y=1;
                for(int b=1;b<16;++b)if(m>>b&1)y=y*(p+x[a]-x[b])%p;
                values[m][a]=y;
            }
    }
    bool pencil(int i,int j,int k) const {
        auto& a=cubics[i];auto& b=cubics[j];auto& c=cubics[k];
        for(int r=0;r<3;++r) {
            int t=(r+1)%3;
            if(((b[r]-a[r])*(c[t]-a[t])-(b[t]-a[t])*(c[r]-a[r]))%p)return false;
        }
        return true;
    }
    bool possible(Quartet e) const {
        for(int l=0;l<3;++l){
            int a=e[(l+1)%4],b=e[(l+2)%4],c=e[(l+3)%4];
            int i=a&~(b|c),j=b&~(a|c),k=c&~(a|b);
            if(pop(i)==3&&pop(j)==3&&pop(k)==3&&!pencil(i,j,k))return false;
        }
        // Translate one head to zero. Take a vertex meeting all three others.
        int o=0;
        while(o<4){
            bool ok=true;
            for(int j=0;j<4;++j)if(!(e[o]&e[j]))ok=false;
            if(ok)break;
            ++o;
        }
        if(o==4)abort();
        swap(e[0],e[o]);
        int m=e[0]&~(e[1]|e[2]|e[3]);
        if(!m)abort();
        int a=__builtin_ctz(m);
        U d[4][16]={};
        for(int j=1;j<4;++j){
            int z=ALL&~(e[0]|e[j]);
            if(pop(z)!=6||!values[z][a])abort();
            U scale=power(values[z][a],p-2);
            for(int i=1;i<16;++i)d[j][i]=scale*values[z][i]%p;
        }
        for(int i=1;i<16;++i){
            U y=-1;
            for(int j=0;j<4;++j)if(!(e[j]>>i&1))y=d[j][i];
            if(y==-1)abort();
            for(int j=0;j<4;++j)if((d[j][i]!=y)!=bool(e[j]>>i&1))return false;
        }
        return true;
    }
};
void solve(const set<Z>& possible,const vector<int>& masks,const vector<Cubic>& coeff,
           const set<Triple>& universal) {
    set<int> primes;
    for(Z d:possible){
        if(d>numeric_limits<int>::max())abort();
        for(Z a=3;a*a<=d;a+=2)if(d%a==0){
            if(a%16==1)primes.insert(int(a));
            while(d%a==0)d/=a;
        }
        if(d>1&&d%16==1)primes.insert(int(d));
    }
    cout<<"candidate primes "<<primes.size()<<"\n";
    if(primes.size()!=30)abort();
    for(int p:primes){
        Grid g(p,masks,coeff);
        int nt=0;
        long long tested=0;
        set<Quartet> hits;
        for(int i:masks)for(int j:masks)if(i<j&&!(i&j))
            for(int k:masks)if(j<k&&!((i|j)&k)&&g.pencil(i,j,k)){
                if(universal.count({i,j,k}))continue;
                ++nt;
                complete({i,j,k},[&](Quartet e){
                    ++tested;
                    if(g.possible(e)){
                        sort(e.begin(),e.end());
                        hits.insert(e);
                    }
                });
            }
        cout<<p<<": "<<nt<<" non-universal triangles, "<<tested<<" completions, "
            <<hits.size()<<" quartets";
        if(!hits.empty()){
            auto e=*hits.begin();
            cout<<"  example "<<e[0]<<" "<<e[1]<<" "<<e[2]<<" "<<e[3];
        }
        cout<<endl;
        if(hits.size()!=(p==17?13017u:p==97?2u:p==337?4u:0u))abort();
        if(show_supports)for(auto e:hits)cout<<"S "<<p<<" "<<g.x[1]<<" "<<e[0]<<" "<<e[1]<<" "<<e[2]<<" "<<e[3]<<"\n";
    }
}

int main(int argc,char** argv) {
    if(argc==2&&string(argv[1])=="--supports")show_supports=true;
    else if(argc!=1)return 2;
    vector<int> masks;
    vector<Cubic> coeff(65536);
    for(int i=2;i<=ALL;i+=2) if(pop(i)==3) {
        masks.push_back(i);
        coeff[i]=locator(i);
    }
    set<Triple> universal;
    set<Z> possible;
    int triples=0;
    for(int i:masks) for(int j:masks) if(i<j&&!(i&j))
        for(int k:masks) if(j<k&&!((i|j)&k)){
            ++triples;
            Z d=obstruction(coeff[i],coeff[j],coeff[k]);
            if(!d) universal.insert({i,j,k});
            else {
                while(d%2==0) d/=2;
                if(d>1) possible.insert(d);
            }
        }
    cerr<<"triples "<<triples<<" universal "<<universal.size()<<" gcd values "<<possible.size()<<"\n";

    set<Quartet> survivors;
    long long tested=0;
    for(auto t:universal) complete(t,[&](Quartet e){
        ++tested;
        int good=0;
        for(int l=0;l<4;++l){
            int a=e[(l+1)%4],b=e[(l+2)%4],c=e[(l+3)%4];
            Triple q={a&~(b|c), b&~(a|c), c&~(a|b)};
            if(pop(q[0])!=3||pop(q[1])!=3||pop(q[2])!=3) continue;
            sort(q.begin(),q.end());
            if(!universal.count(q))return;
            ++good;
        }
        if(good<2)abort();
        sort(e.begin(),e.end());
        survivors.insert(e);
    });
    cerr<<"universal completions "<<tested<<" surviving quartets "<<survivors.size()<<"\n";
    if(triples!=1401400||universal.size()!=28||possible.size()!=73||tested!=393120||!survivors.empty()) abort();
    solve(possible,masks,coeff,universal);
}
