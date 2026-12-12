// Exclude eleven marked four-site lines with two intersecting anchors
// and six crossings. See intersecting-lines.md for the reduction to F_65537.
// Compile with a C++17 compiler and assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

#ifdef NDEBUG
#error "The census requires assertions."
#endif

namespace {
constexpr int prime = 65537;
constexpr int all = 65535;
constexpr int finite = all ^ 1;
constexpr int grid = 511; // Nine private anchor pairs.

// Iterate a snapshot of a site mask (or a nine-bit grid mask) in ascending
// order.
#define EACH(i, set)                                                           \
  for (int remaining_##i = (set), i = 0;                                       \
       remaining_##i && (i = __builtin_ctz(remaining_##i), true);              \
       remaining_##i &= remaining_##i - 1)

int size(int s) { return __builtin_popcount(s); }
int bit(int i) { return 1 << i; }

int power(int a, int b) {
  int y = 1;
  for (; b; b >>= 1, a = 1LL * a * a % prime)
    if (b & 1)
      y = 1LL * y * a % prime;
  return y;
}

// Site zero is the horizontal point at infinity. All other abscissae
// are 1 / (z^i - 1) after the projective change of coordinates.
int ratio[16][16][16];
void setup() {
  for (int i = 2; i * i <= prime; ++i)
    assert(prime % i != 0);
  int z = power(3, (prime - 1) / 16);
  assert(power(z, 8) == prime - 1);
  int x[16]{};
  EACH(i, finite) {
    int den = power(z, i) - 1;
    assert(den > 0);
    x[i] = power(den, prime - 2);
  }
  EACH(i, finite) EACH(j, finite ^ bit(i)) {
    int diff = (x[j] + prime - x[i]) % prime;
    assert(diff != 0);
    int inv = power(diff, prime - 2);
    EACH(k, finite ^ bit(i) ^ bit(j))
    ratio[i][j][k] = 1LL * (x[k] + prime - x[i]) * inv % prime;
  }
}

int translate(int s, int u) {
  int b = 0;
  EACH(i, s) b |= bit(i * u % 16);
  return b;
}

// A and B omit their shared site zero. Order the masks numerically,
// and keep the least unordered pair under the odd multipliers.
bool canonical(int a, int b) {
  for (int u = 3; u < 16; u += 2) {
    int l = translate(a, u), h = translate(b, u);
    if (l > h)
      std::swap(l, h);
    if (l < a || (l == a && h < b))
      return false;
  }
  return true;
}

using Histogram = std::array<std::uint64_t, 19>;
Histogram capacity{}, partial{}, assigned{}, threeCandidates{};
int orbits = 0;
int A, B, choice;
int leftSite[9], rightSite[9], labels[16][9], demand[9], marks[9], y[16];
std::vector<int> multi[16];

// A candidate is a marked set, even when two lines coincide after
// reduction. It prescribes values at the free sites that it contains.
struct Candidate {
  int sites;
  int value[2];
};
int ordinate(int a, int b, int c) {
  return a == 0 ? y[b]
                : (y[a] + 1LL * (prime + y[b] - y[a]) * ratio[a][b][c]) % prime;
}
bool compatible(const Candidate &l, const Candidate &m) {
  if (size(l.sites & m.sites) > 1)
    return false;
  for (int j = 0; j < 2; j++)
    if (l.value[j] >= 0 && m.value[j] >= 0 && l.value[j] != m.value[j])
      return false;
  return true;
}

void check(int freeSites) {
  int f = size(freeSites);
  assert(f <= 2);
  assigned[f]++;
  // ok[i] lists the higher numbered sites that can still pair with i.
  int ok[16];
  for (int i = 0; i < 16; i++)
    ok[i] = all & ~(bit(i + 1) - 1);
  auto ban = [&](int s) {
    assert(size(s) == 4);
    EACH(i, s) ok[i] &= ~s;
  };
  ban(A | 1);
  ban(B | 1);
  EACH(t, choice) ban(marks[t] | bit(leftSite[t]) | bit(rightSite[t]));

  // The two smallest known sites determine the line, including the
  // horizontal case. The remaining two sites may be known or free.
  std::vector<Candidate> lines;
  int known = all ^ freeSites;
  EACH(a, known) EACH(b, ok[a] & known) {
    int more = 0;
    EACH(i, freeSites) {
      auto allowed = [&](int j) {
        return (ok[std::min(i, j)] & bit(std::max(i, j))) != 0;
      };
      if (allowed(a) && allowed(b))
        more |= bit(i);
    }
    EACH(c, ok[a] & ok[b] & known)
    if (ordinate(a, b, c) == y[c])
      more |= bit(c);
    EACH(c, more) EACH(d, more & ok[c]) {
      Candidate l = {bit(a) | bit(b) | bit(c) | bit(d), {-1, -1}};
      int j = 0;
      EACH(i, freeSites) {
        if (l.sites & bit(i))
          l.value[j] = ordinate(a, b, i);
        ++j;
      }
      for (std::size_t k = 0; k < lines.size(); ++k)
        if (compatible(l, lines[k]))
          for (std::size_t h = 0; h < k; h++)
            assert(!compatible(l, lines[h]) || !compatible(lines[h], lines[k]));
      lines.push_back(l);
    }
  }
  if (lines.size() >= 3)
    threeCandidates[f]++;
}

// Complete the demands with sites marked by a single crossing.
// For two singletons on the same crossing use increasing order.
void singles(int rem, int t, int lower) {
  while (t < 9 && !demand[t]) {
    t++;
    lower = 0;
  }
  if (t == 9) {
    check(rem);
    return;
  }
  EACH(i, rem & ~(bit(lower) - 1)) {
    y[i] = labels[i][t];
    marks[t] |= bit(i);
    demand[t]--;
    singles(rem ^ bit(i), t, i + 1);
    marks[t] ^= bit(i);
    demand[t]++;
  }
}

// Try all subsets of sites carrying multiple marks in increasing order.
// We may stop adding such sites whenever all demands fit as singletons.
void visit(int rem, int possible, int needed) {
  if (needed <= size(rem)) {
    partial[size(rem) - needed]++;
    singles(rem, 0, 0);
  }
  EACH(i, possible) {
    possible ^= bit(i);
    for (int m : multi[i])
      if ((m & choice) == m) {
        bool valid = true;
        EACH(t, m) if (!demand[t]) valid = false;
        if (!valid)
          continue;
        y[i] = labels[i][__builtin_ctz(m)];
        EACH(t, m) {
          demand[t]--;
          marks[t] |= bit(i);
        }
        visit(rem ^ bit(i), possible, needed - size(m));
        EACH(t, m) {
          demand[t]++;
          marks[t] ^= bit(i);
        }
      }
  }
}

void orbit() {
  orbits++;
  int z = 0;
  EACH(i, A) {
    y[i] = 0;
    EACH(j, B) {
      y[j] = 1;
      leftSite[z] = i;
      rightSite[z] = j;
      z++;
    }
  }
  assert(z == 9);
  int exterior = finite ^ A ^ B;
  int saving = 0, possible = 0;
  EACH(i, exterior) {
    multi[i].clear();
    int best = 1;
    for (int t = 0; t < 9; t++)
      labels[i][t] = ratio[leftSite[t]][rightSite[t]][i];
    for (int s = 0; s < 9; s++) {
      int m = 0;
      for (int t = 0; t < 9; t++)
        if (labels[i][t] == labels[i][s])
          m |= bit(t);
      if (__builtin_ctz(m) != s)
        continue;
      assert(size(m) <= 3);
      best = std::max(best, size(m));
      // A crossing through this site need not mark it. Keep every subset.
      for (int k = m; k; k = (k - 1) & m)
        if (size(k) >= 2)
          multi[i].push_back(k);
    }
    saving += best - 1;
    if (best >= 2)
      possible |= bit(i);
  }
  capacity[saving]++;
  if (saving < 3)
    return;
  for (choice = 0; choice <= grid; choice++)
    if (size(choice) == 6) {
      for (int t = 0; t < 9; t++) {
        demand[t] = (choice & bit(t)) ? 2 : 0;
        marks[t] = 0;
      }
      visit(exterior, possible, 12);
    }
}
} // namespace

int main() {
  setup();
  for (A = 2; A <= finite; A += 2)
    if (size(A) == 3) {
      int other = finite ^ A;
      for (B = other; B > A; B = (B - 1) & other)
        if (size(B) == 3 && canonical(A, B))
          orbit();
    }
  assert(orbits == 6411);
  assert((capacity == Histogram{1117, 2036, 1865, 929, 389, 65, 10}));
  assert((partial == Histogram{22241, 1379, 32}));
  assert((assigned == Histogram{6876720, 174600, 336}));
  assert((threeCandidates == Histogram{758, 6111, 336}));
  std::printf("%d anchor orbits, no compatible triple of additional supports\n",
              orbits);
  for (int i = 0; i < 3; i++)
    std::printf(
        "free %d, partial %llu, assignments %llu, three candidates %llu\n", i,
        (unsigned long long)partial[i], (unsigned long long)assigned[i],
        (unsigned long long)threeCandidates[i]);
}
