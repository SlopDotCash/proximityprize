// Count potential pencils of three disjoint split cubics on the 256-grid.
// Necessary tests only. Collisions in the additive fingerprint can increase
// the result. All residues in the last test are computed modulo 65537.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

namespace {
using U = std::uint64_t;
using F = std::int64_t;
constexpr F q = 65537;
constexpr int n = 256;
using Triple = std::array<int,3>;
struct Item {
    U key;
    Triple a;
    bool operator<(const Item &other) const { return key < other.key; }
};
F z[n];
int index_of[q];
U fingerprint[n];
void require(bool ok) {
    if (!ok) std::exit(1);
}
F mul(F a, F b) { return a*b%q; }
F sub(F a, F b) { return (a+q-b)%q; }
F power(F x, int k) {
    F a = 1;
    for (; k; k >>= 1, x=mul(x,x))
        if (k&1) a=mul(a,x);
    return a;
}
bool contains(const Triple& a, int j) {
    return a[0]==j || a[1]==j || a[2]==j;
}
F locator(const Triple& a, F y) {
    F s=1;
    for (int x:a) s=mul(s,sub(y,z[x]));
    return s;
}
F sum(const Triple& a) {
    return (z[a[0]]+z[a[1]]+z[a[2]])%q;
}
bool ratios(const Triple& a, const Triple& b, const Triple& base) {
    U key[3]{};
    for (int j=0;j<3;++j) {
        for (int r:a) key[j]+=fingerprint[(r+n-base[j])%n];
        for (int r:b) key[j]-=fingerprint[(r+n-base[j])%n];
    }
    return key[0]==key[1] && key[1]==key[2];
}
bool possible(const Triple& a, const Triple& b, int v) {
    for (int j:a) if (contains(b,j)) return false;
    // A monic member in the span vanishing at 1 is uniquely determined.
    F x=locator(a,1), y=locator(b,1);
    if (x==y || mul(y,locator(a,z[v]))!=mul(x,locator(b,z[v]))) return false;
    F total=mul(sub(mul(y,sum(a)),mul(x,sum(b))),power(sub(y,x),q-2));
    F last=sub(sub(total,1),z[v]);
    int k=index_of[last];
    if (k<=0 || k==v || contains(a,k) || contains(b,k)) return false;
    Triple base{0,v,k};
    return mul(y,locator(a,last))==mul(x,locator(b,last))
        && ratios(a,b,base) && ratios(a,base,b) && ratios(base,b,a);
}
// If four disjoint monic quadratics are in one pencil and one
// pair is nonantipodal, all four must have the same product.
void pair_check(int v) {
    using Bucket = std::vector<int>;
    std::map<std::pair<U,F>, Bucket> table;
    F ratio[n]{};
    U key[n]{};
    for (int i=1;i<n;++i) if (i!=v) {
        key[i]=fingerprint[i]-fingerprint[(i+n-v)%n];
        ratio[i]=mul(sub(1,z[i]),power(sub(z[v],z[i]),q-2));
    }
    for (int i=1;i<n;++i) if (i!=v)
        for (int j=i+1;j<n;++j) if (j!=v)
            table[{key[i]+key[j],mul(ratio[i],ratio[j])}].push_back((i+j)%n);
    for (const auto& kv:table)
        if (kv.second.size()>=3)
            for (int s:kv.second) require(s==v);
}
U count(int v) {
    std::vector<Item> items;
    items.reserve(254*253*252/6);
    U key[n]{};
    for (int i=1;i<n;++i) if (i!=v)
        key[i]=fingerprint[i]-fingerprint[(i+n-v)%n];
    for (int i=1;i<n;++i) if (i!=v)
        for (int j=i+1;j<n;++j) if (j!=v)
            for (int k=j+1;k<n;++k) if (k!=v)
                items.push_back({key[i]+key[j]+key[k],{i,j,k}});
    require(items.size()==254*253*252/6);
    std::sort(items.begin(),items.end());
    U result=0;
    for (std::size_t i=0;i<items.size();++i)
        for (std::size_t j=i+1;j<items.size() && items[i].key==items[j].key;++j)
            result+=possible(items[i].a,items[j].a,v);
    return result;
}
}  // namespace

int main() {
    for (int d=2;d<=256;++d) require(q%d!=0);
    std::fill_n(index_of,q,-1);
    F g=power(3,256);
    require(power(g,n)==1 && power(g,n/2)==q-1);
    for (int i=0;i<n;++i) {
        z[i]=power(g,i);
        require(index_of[z[i]]<0);
        index_of[z[i]]=i;
    }
    // Apply a linear map from path vectors to Z/(2^64). Assign any
    // weights at the leaves and sum child weights going towards the root.
    U x=2317;
    for (int j=1;j<128;j+=2) {
        x ^= x<<13; x ^= x>>7; x ^= x<<17;
        fingerprint[j]=x;
    }
    for (int s=2;s<=64;s*=2)
        for (int j=s;j<128;j+=2*s)
            fingerprint[j]=fingerprint[j/2]+fingerprint[128-j/2];
    fingerprint[128]=2*fingerprint[64];
    for (int j=129;j<256;++j) fingerprint[j]=fingerprint[256-j];
    U total=0;
    for (int v=1;v<=64;v*=2) {
        pair_check(v);
        U a=count(v);
        require(a < (U(1)<<40));
        total+=a*(16384/v);
        std::cout << "Gap " << v << " candidates " << a << std::endl;
    }
    std::cout << "Weighted total " << total << std::endl;
    require(total <= 13554688);
}
