// Arithmetic modulo 2^128 - 159 shared by the cubic censuses.
#pragma once
#include <cstdint>
namespace {
using F = __uint128_t;
using U = std::uint64_t;
constexpr F p = F(0) - 159;
F add(F a, F b) {
    F x = a + b;
    if (x < a)
        return x + 159;
    return x >= p ? x - p : x;
}
F sub(F a, F b) { return a >= b ? a - b : p - (b - a); }
F mul(F a, F b) {
    // Form the product lo + 2^128 hi using four 64-bit limbs.
    F v = F(U(a)) * U(b);
    F t = (a >> 64) * U(b) + (v >> 64);
    F u = F(U(a)) * (b >> 64) + U(t);
    F hi = (a >> 64) * (b >> 64) + (t >> 64) + (u >> 64);
    F lo = (u << 64) | U(v);
    // Fold hi back with 2^128 = 159 (mod p), then fold the carry.
    F w = F(U(hi)) * 159;
    F z = (hi >> 64) * 159 + (w >> 64);
    F h = (z << 64) | U(w);
    F r = lo + h;
    return add(r >= p ? r - p : r, ((z >> 64) + (r < lo)) * 159);
}
F power(F a, F b) {
    F v = 1;
    for (; b; b >>= 1, a = mul(a, a))
        if (b & 1)
            v = mul(v, a);
    return v;
}
}
