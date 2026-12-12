// Radius six for dimension eight on the sixteenth roots of unity.
// See docs/research/proximity-gap/thirteen-septics.md. No random choices.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

#ifdef NDEBUG
#error The census requires assertions
#endif

namespace {
using std::array;
using std::vector;
using std::set;
using std::map;
using std::cout;
using std::endl;
using Field = std::uint64_t;
constexpr Field p = 2013265921;
constexpr int all = 65535;
using Vec = array<Field,8>;
using Masks = vector<int>;

Field mul(Field a, Field b) { return a*b%p; }
Field add(Field a, Field b) { return a+b >= p ? a+b-p : a+b; }
Field sub(Field a, Field b) { return a < b ? a+p-b : a-b; }
Field power(Field x, Field n) {
    Field y = 1;
    while (n) {
        if (n & 1) y = mul(x,y);
        x = mul(x,x);
        n >>= 1;
    }
    return y;
}
Field inv(Field x) { assert(x != 0); return power(x,p-2); }
int size(int m) { return __builtin_popcount(static_cast<unsigned>(m)); }
int bit(int i) { return 1 << i; }
int first(int m) { assert(m); return __builtin_ctz(static_cast<unsigned>(m)); }

Vec powers[16], locator[65536];
Field inverse[16][16], reciprocal[65536][16];
Masks layer[7];

// At most four unreduced products fit in a uint64_t.
template<int r>
Field dot(const Vec &c, const Vec &s, int start = 0) {
    static_assert(r <= 6);
    Field a = 0, b = 0;
    for (int i=0; i<=std::min(r,3); ++i) a += c[i]*s[start+i];
    for (int i=4; i<=r; ++i) b += c[i]*s[start+i];
    return add(a%p,b%p);
}
void init() {
    for (Field d=2; d*d<=p; ++d) assert(p%d);
    Field g = power(31,(p-1)/16);
    assert(g == 196396260 && power(g,8) == p-1);
    for (int x=0; x<16; ++x)
        for (int i=0; i<8; ++i) powers[x][i] = power(g,x*i);
    for (int x=0; x<16; ++x)
        for (int y=0; y<16; ++y)
            if (x!=y) inverse[x][y] = inv(sub(powers[x][1],powers[y][1]));
    locator[0][0] = 1;
    for (int m=1; m<=all; ++m) {
        int r = size(m);
        if (r>6) continue;
        layer[r].push_back(m);
        int i = first(m);
        auto &c = locator[m];
        auto &prev = locator[m^bit(i)];
        for (int j=0; j<=r; ++j)
            c[j] = sub(j ? prev[j-1] : 0, mul(powers[i][1],prev[j]));
        if (r>=4)
            for (int x=0; x<16; ++x)
                if (!(m&bit(x))) reciprocal[m][x] = inv(dot<6>(c,powers[x]));
    }
    assert(layer[4].size()==1820 && layer[5].size()==4368 && layer[6].size()==8008);
}

// Sums over the first exclusive set, with barycentric weights on the union.
Vec seed(int a, int both) {
    Vec q{};
    for (int i=a; i; i&=i-1) {
        int x = first(i);
        Field v = 1;
        for (int j=both^bit(x); j; j&=j-1) v = mul(v,inverse[x][first(j)]);
        for (int k=0; k<8; ++k) q[k] = add(q[k],mul(v,powers[x][k]));
    }
    return q;
}
Vec shift(Vec s, Field t, int i) {
    for (int k=0; k<8; ++k) s[k] = add(s[k],mul(t,powers[i][k]));
    return s;
}
// Lagrange numerators tell which coordinates actually carry errors.
int support(int m, const Vec &s) {
    int result = 0;
    for (int a=m; a; a&=a-1) {
        int b = bit(first(a));
        if (dot<5>(locator[m^b],s)) result |= b;
    }
    return result;
}

// One shared point. At (14,4) use two shifts, at (16,5) use three.
template<int r>
void pencil() {
    static_assert(r==4 || r==5);
    constexpr int target = r==4 ? 5 : 3;
    int pairs = 0, high = 0;
    for (int a:layer[r-1]) for (int b:layer[r-1]) {
        if (a>=b || (a&b) || ((a|b)&1)) continue;
        ++pairs;
        Vec q = seed(a,a|b|1);
        Masks base;
        map<Field,Masks> groups;
        for (int m:layer[r]) {
            Field u = dot<r>(locator[m],q), v = dot<r>(locator[m],q,1);
            if (u!=v || (r==5 && dot<r>(locator[m],q,2)!=u)) continue;
            if (m&1) {
                if (!u) base.push_back(m);
            } else {
                groups[mul(sub(0,u),reciprocal[m][0])].push_back(m);
            }
        }
        assert(base.size()<=3);
        for (auto &[t,group]:groups) {
            if (group.size()+base.size()<target) continue;
            Vec s = shift(q,t,0);
            set<int> hits;
            for (int m:base) hits.insert(support(m,s));
            for (int m:group) hits.insert(support(m,s));
            high = std::max(high,int(hits.size()));
        }
    }
    assert(pairs==(r==4 ? 50050 : 225225) && high==target);
    cout << "pencil at radius " << r << ": " << pairs << " pairs, maximum " << high << endl;
}

// Any six five-subsets of fifteen sites with intersections <=1 have
// exactly one distinct site per pair. Exclude even five such supports.
struct Point {
    array<Field,3> v;
    int mask;
    Field prefix;
};
void exclude_design() {
    int pairs = 0, lines = 0, points = 0, fours = 0;
    vector<Point> entries;
    for (int a:layer[4]) for (int b:layer[4]) {
        if (a>=b || (a&b) || ((a|b)&1)) continue;
        ++pairs;
        int joint = a|b|1, free = all^joint;
        Vec q = seed(a,joint);
        entries.clear();
        Field product = 1;
        int line = 0;
        array<Field,3> coeff{};
        for (int t=free; t; t=(t-1)&free) if (size(t)==3)
            for (int i=a; i; i&=i-1) for (int j=b; j; j&=j-1) {
                int m = t|bit(first(i))|bit(first(j));
                auto &c = locator[m];
                Field u = dot<5>(c,q), v = dot<5>(c,q,1), w = dot<5>(c,q,2);
                Field d = dot<5>(c,powers[0]);
                assert(d);
                if (u==v && v==w) {
                    assert(!line);
                    line = m;
                    coeff = {u,v,d};
                    ++lines;
                    continue;
                }
                // Cross product of the two rows, up to a global sign.
                Field x = mul(d,sub(w,v)), y = mul(d,sub(u,v));
                Field z = sub(mul(v,v),mul(u,w));
                entries.push_back({{x,y,z},m,product});
                product = mul(product,x ? x : y);
                ++points;
            }
        // One field inversion for the whole batch of normalizations.
        Field acc = inv(product);
        for (auto it=entries.rbegin(); it!=entries.rend(); ++it) {
            auto &v = it->v;
            Field scale = mul(acc,it->prefix);
            acc = mul(acc,v[0] ? v[0] : v[1]);
            for (auto &x:v) x = mul(x,scale);
        }
        assert(acc==1);
        std::sort(entries.begin(),entries.end(),[](const Point &x,const Point &y) {
            return x.v < y.v;
        });
        for (size_t i=0,j; i<entries.size(); i=j) {
            auto &v = entries[i].v;
            j = i+1;
            while (j<entries.size() && entries[j].v==v) ++j;
            bool extra = line && !add(add(mul(coeff[0],v[0]),mul(coeff[1],v[1])),mul(coeff[2],v[2]));
            if (j-i+extra<2) continue;
            Masks group;
            for (size_t k=i; k<j; ++k) group.push_back(entries[k].mask);
            if (extra) group.push_back(line);
            for (size_t u=0; u<group.size(); ++u) for (size_t w=u+1; w<group.size(); ++w) {
                int c = group[u], d = group[w];
                if (size(c&d)!=1 || size(joint|c|d)!=14) continue;
                ++fours;
                for (size_t r=w+1; r<group.size(); ++r) {
                    int e = group[r];
                    assert(size(c&e)!=1 || size(d&e)!=1 || size(joint|c|d|e)!=15);
                }
            }
        }
    }
    assert(pairs==225225 && lines==2520 && points==126123480 && fours==5502);
    cout << "design: " << pairs << " pairs, " << lines << " lines, " << points
         << " points, " << fours << " fours, no five" << endl;
}

set<std::pair<int,Vec>> seen;
int high5 = 0, high6 = 0, rich = 0;
map<int,int> histogram;

void lift(int x, Vec child, int count) {
    child[7] = 0;
    auto nz = std::find_if(child.begin(),child.end(),[](Field a){return a!=0;});
    assert(nz!=child.end());
    Field scale = inv(*nz);
    for (auto &v:child) v = mul(v,scale);
    if (!seen.emplace(x,child).second) return;
    ++histogram[count];
    high5 = std::max(high5,count);
    Vec q{};
    Field a = powers[x][1];
    for (int j=0; j<7; ++j) q[j+1] = add(child[j],mul(a,q[j]));
    // Only words with six actual errors away from x can be new.
    map<Field,int> extra;
    for (int m:layer[6]) {
        if (m&bit(x)) continue;
        Field u = dot<6>(locator[m],q), v = dot<6>(locator[m],q,1);
        if (v!=mul(a,u)) continue;
        Field t = mul(sub(0,u),reciprocal[m][x]);
        if (support(m,shift(q,t,x))==m) ++extra[t];
    }
    high6 = std::max(high6,count);
    for (auto &[t,number]:extra) high6 = std::max(high6,count+number);
    assert(high6<=13);
}

// Multiplication and reciprocal scaling act on the support problem:
// v_d(a/x) is a reversed and scaled v_d(x) up to an invertible diagonal.
int reflect(int m, int c) {
    int y = 0;
    for (int j=m; j; j&=j-1) y |= bit((c+16-first(j))%16);
    return y;
}
int rotate_half(int m) { return ((m&255)<<8)|(m>>8); }
std::pair<int,int> ordered(int a,int b) { return {std::min(a,b),std::max(a,b)}; }
bool canonical(int a, int b, int c) {
    auto pair = ordered(a,b);
    int u = reflect(a,c), v = reflect(b,c);
    if (ordered(u,v)<pair) return false;
    if (c!=8) return true;
    return ordered(rotate_half(a),rotate_half(b))>=pair &&
           ordered(rotate_half(u),rotate_half(v))>=pair;
}

void five() {
    int pairs = 0;
    using Key = std::pair<Field,Field>;
    vector<std::pair<Key,int>> pts;
    for (int gap=1; gap<=8; ++gap) {
        int common = 1|bit(gap);
        Field y = powers[gap][1], factor = inv(sub(y,1));
        for (int a:layer[3]) for (int b:layer[3]) {
            if (a>=b || (a&b) || ((a|b)&common) || !canonical(a,b,gap)) continue;
            ++pairs;
            Vec q = seed(a,a|b|common);
            Masks base;
            map<Field,Masks> horizontal, vertical;
            pts.clear();
            for (int m:layer[5]) {
                Field u = dot<5>(locator[m],q), v = dot<5>(locator[m],q,1);
                // s=q+t*v(1)+w*v(y) lies in the span on m precisely if
                //   t*C_m(1) = (v-y*u)/(y-1), w*C_m(y) = (u-v)/(y-1).
                Field left = sub(v,mul(y,u)), right = sub(u,v);
                if (((m&1) && left) || ((m&bit(gap)) && right)) continue;
                Field t = mul(mul(left,factor),reciprocal[m][0]);
                Field w = mul(mul(right,factor),reciprocal[m][gap]);
                if ((m&common)==common) base.push_back(m);
                else if (m&1) horizontal[w].push_back(m);
                else if (m&bit(gap)) vertical[t].push_back(m);
                else pts.push_back({{t,w},m});
            }
            // Add line intersections as markers. A line-only point
            // has all its supports through one site, already bounded by four().
            for (auto &[w,h]:horizontal) for (auto &[t,v]:vertical)
                pts.push_back({{t,w},0});
            std::sort(pts.begin(),pts.end());
            for (size_t i=0,j; i<pts.size(); i=j) {
                auto [t,w] = pts[i].first;
                j = i+1;
                while (j<pts.size() && pts[j].first==pts[i].first) ++j;
                auto h = horizontal.find(w), v = vertical.find(t);
                size_t raw = base.size()+j-i+(h==horizontal.end()?0:h->second.size())
                                        +(v==vertical.end()?0:v->second.size());
                if (raw<6) continue;
                Vec s = shift(shift(q,t,0),w,gap);
                set<int> hits;
                for (int m:base) hits.insert(support(m,s));
                if (h!=horizontal.end()) for (int m:h->second) hits.insert(support(m,s));
                if (v!=vertical.end()) for (int m:v->second) hits.insert(support(m,s));
                for (size_t k=i; k<j; ++k)
                    if (pts[k].second) hits.insert(support(pts[k].second,s));
                if (hits.size()<6) continue;
                ++rich;
                for (int x=0; x<16; ++x) {
                    int count = 0;
                    for (int m:hits) count += !(m&bit(x));
                    if (count>=6) lift(x,s,count);
                }
            }
        }
        cout << "gap " << gap << ", cumulative pairs " << pairs << ", lifts "
             << seen.size() << ", maximum " << high6 << endl;
    }
    assert(pairs==113155 && rich==32527 && seen.size()==54836);
    assert(high5==11 && high6==13);
    const map<int,int> expected{{6,49482},{7,4912},{8,357},{9,68},{11,17}};
    assert(histogram==expected);
    cout << "five-error child sizes and frequencies";
    for (auto &[count,freq]:histogram) cout << " " << count << ":" << freq;
    cout << endl;
}
} // namespace

int main() {
    init();
    pencil<4>();
    pencil<5>();
    exclude_design();
    five();
}
