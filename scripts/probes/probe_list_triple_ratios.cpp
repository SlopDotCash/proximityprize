// Bound cubic locator ratio buckets on the order-256 grid.
// After chord transfer, powers and rotation reduce all nonantipodal
// cases to seven gaps. Further coincidences in the auxiliary prime
// can only increase these upper bounds.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int n = 256;
constexpr int p = 998244353;
void require(bool test) {
    if (!test) std::exit(1);
}
int mul(int a, int b) {
    return static_cast<int>(static_cast<std::int64_t>(a)*b % p);
}
int power(int a, int b) {
    int z = 1;
    for (; b; b >>= 1, a = mul(a,a)) {
        if (b & 1) z = mul(z,a);
    }
    return z;
}
}  // namespace

// Count ordered pairs in all buckets, including triples containing a
// common-product pair. This is separate from the maximum below.
std::uint64_t energy(std::vector<int> &values) {
    std::sort(values.begin(), values.end());
    std::uint64_t result = 0, run = 0;
    for (std::size_t i=0; i<values.size(); ++i) {
        if (i && values[i]!=values[i-1]) run = 0;
        result += 2*run+1;
        ++run;
    }
    return result;
}

int main() {
    for (int i=2; i*i<=p; ++i) require(p%i != 0);
    int g = power(3,(p-1)/n);
    require(power(g,n)==1 && power(g,n/2)==p-1);
    int root[n];
    for (int i=0; i<n; ++i) root[i]=power(g,i);

    int caps[7]={5,5,5,5,5,5,6};
    for (int v=1, index=0; v<=64; v*=2, ++index) {
        int ratio[n]{};
        for (int i=1; i<n; ++i) if (i!=v) {
            int u = (1+p-root[i])%p;
            int w = (root[v]+p-root[i])%p;
            ratio[i] = mul(u,power(w,p-2));
            require(ratio[i] != 0);
        }
        std::vector<int> pairs, triples;
        triples.reserve(254*253*252/6);
        for (int i=1; i<n; ++i) if (i!=v)
            for (int j=i+1; j<n; ++j) if (j!=v) {
                int first = mul(ratio[i],ratio[j]);
                pairs.push_back(first);
                for (int k=j+1; k<n; ++k) if (k!=v)
                    triples.push_back(mul(first,ratio[k]));
            }
        require(pairs.size()==254*253/2 && triples.size()==254*253*252/6);
        auto e2 = energy(pairs), e3 = energy(triples);
        std::cout << "Pair and triple energies " << e2 << " " << e3 << std::endl;
        require(e2<=49000 && e3<=7031500);

        std::vector<int> values;
        values.reserve(254*253*252/6);
        for (int i=1; i<n; ++i) if (i!=v)
            for (int j=i+1; j<n; ++j) if (j!=v && (i+j)%n!=v) {
                int first = mul(ratio[i],ratio[j]);
                for (int k=j+1; k<n; ++k)
                    if (k!=v && (i+k)%n!=v && (j+k)%n!=v)
                        values.push_back(mul(first,ratio[k]));
            }
        // One common-product pair has been removed with the two anchors.
        int excluded = (v%2 ? 127 : 126)*252;
        require(static_cast<int>(values.size())==254*253*252/6-excluded);
        std::sort(values.begin(),values.end());
        // A non-product triple can collide with the value of a
        // product pair and one extra label. Retain the extra label.
        int overlaps=0;
        for (int i=1; i<n; ++i) if (i!=v) {
            int key=mul(ratio[i],power(root[v],p-2));
            auto block=std::equal_range(values.begin(),values.end(),key);
            overlaps+=static_cast<int>(block.second-block.first);
        }
        require(overlaps<=514);
        int largest=1, run=1, threes=0;
        for (std::size_t i=1; i<values.size(); ++i) {
            run = (values[i]==values[i-1]) ? run+1 : 1;
            largest = std::max(largest,run);
            require(run<=6);
            // The new member completes C(run-1,2) unordered triples.
            threes+=(run-1)*(run-2)/2;
        }
        std::cout << "Gap " << v << " largest " << largest << std::endl;
        require(largest==caps[index]);
        require(threes<=5300);
        std::cout << "Ordinary threes " << threes
                  << " overlaps " << overlaps << std::endl;
    }
}
