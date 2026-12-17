// Exact integer enumeration for probe_third_joint_density.py.
// Formula attribution: docs/research/proximity-gap/taylor-intervals.md.
// The checked ranges keep all counts below 2^110. No floating computations.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>

using Integer = __int128_t;

void print_integer(Integer x) {
  if (x < 0) {
    std::cout << '-';
    x = -x;
  }
  if (x >= 10) print_integer(x / 10);
  std::cout << char('0' + x % 10);
}

int main(int argc, char** argv) {
  assert(argc == 6);
  const long long A = std::stoll(argv[1]), D = std::stoll(argv[2]);
  const int m = std::stoi(argv[3]), W = std::stoi(argv[4]), H = std::stoi(argv[5]);
  assert(A > 0 && A < (1LL << 31) && D > 0);
  assert(m > 0 && m <= 200 && W >= 0 && W <= 300 && H >= 0 && H <= 1000000);
  const int V = std::min((Integer(m) * A - 1) / D, Integer(H));
  assert(V <= 1000);

  for (int K = 0; K <= W / 2; ++K) {
    for (int L = 0; L <= std::min(K, W / 3); ++L) {
      Integer source = 0, rank = 0, population = 0, degree_moment = 0;
      std::array<Integer, 11> binding{};
      for (int l = 0; l <= L; ++l) {
        for (int j = 0; j + l <= K && 2 * j + 3 * l <= W; ++j) {
          for (int i = 0; i + 2 * j + 3 * l <= W; ++i) {
            const int x = i + j + l, b = W - i - 2 * j - 3 * l;
            const int q = K - j - l, r = L - l, B = std::min(2 * q, q + r);
            for (int s = 0; s + x <= V; ++s) {
              const int t = s + x;
              const Integer multiplicity = H + 1 - t;
              source += multiplicity * (Integer(m) * A - Integer(D) * t);
              population += multiplicity;
              degree_moment += multiplicity * t;
              if (s >= m) continue;
              const std::array<int, 11> bounds{
                3*s, 2*s+r, 3*b, 2*b+r, b+i+j, b+i+r,
                (6*b+3*i)/4, (4*b+2*i+r)/3, s+B, b+B, (2*b+i+B)/2
              };
              const int gain = *std::min_element(bounds.begin(), bounds.end());
              const int residual = std::max(0, m - s - gain);
              rank += multiplicity * residual;
              // This is a diagnostic only: how many rank units disappear if
              // one inequality is dropped? Tied minima contribute zero.
              for (int k = 0; k < 11; ++k) {
                if (bounds[k] != gain || !residual) continue;
                int next = 1000000;
                for (int a = 0; a < 11; ++a)
                  if (a != k) next = std::min(next, bounds[a]);
                binding[k] += multiplicity * (residual - std::max(0, m - s - next));
              }
            }
          }
        }
      }
      std::cout << K << ' ' << L << ' ';
      for (Integer value : {source, rank, population, degree_moment}) {
        print_integer(value);
        std::cout << ' ';
      }
      for (int a = 0; a < 11; ++a) {
        print_integer(binding[a]);
        std::cout << (a == 10 ? '\n' : ' ');
      }
    }
  }
}
