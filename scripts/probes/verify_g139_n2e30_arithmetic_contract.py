#!/usr/bin/env python3
"""Verify the arithmetic contract for the G139 n=2^30 Phi artifact.

This is a lightweight companion to the retained chunk verifier.  It checks the
small arithmetic facts that connect the public n=2^30 result JSON to the Lean
bridge:

* p is prime, via a recursive Pocklington certificate.
* p - 1 = n * q, with the recorded complete factorization.
* g has exact order n = 2^30.
* if a result JSON is supplied, its half-window and collision fields match the
  expected production-row certificate values.

The release verifier reads the 128 retained chunk binaries. This script checks
primality, factorization, and generator order. Its optional result and independent
JSON checks validate supplied metadata against fixed values and hashes. They do
not recompute the Phi image or verify the chunks. Without JSON inputs the injective
and collision fields are null. Certificate checks stay active under optimization.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from decimal import Decimal
import json
from math import gcd, prod
from pathlib import Path


N = 1 << 30
P = 365375409332725729550921208179070755196377235457
Q = 340282366920938463463374607431768211719
G = 26841566604131443990650262696798142924116991820
DOMAIN_SIZE = N // 2
PHI_IMAGE_SHA256 = "47e60af06c23828d8b4353255b0dca55a4f8b7580692778ec03f6f3f8fabbc6a"
SORTED_RECORD_STREAM_SHA256 = "6e084eb8a7fa66d7e63d8f3855649764ad06a7e2de4dbe4145f34337c372b6f5"

Q_FACTORS = (3, 23, 37, 3251, 11633, 31531, 111774359022899775527551)
LARGE_Q_FACTOR = 111774359022899775527551
LARGE_Q_FACTOR_FACTORS = (2, 3, 5, 5, 23, 2141, 15132351674065319)

P_POCKLINGTON_WITNESSES = {
    2: 5,
    3: 2,
    23: 2,
    37: 2,
    3251: 2,
    11633: 2,
    31531: 2,
    LARGE_Q_FACTOR: 2,
}

LARGE_Q_FACTOR_POCKLINGTON_WITNESSES = {
    2: 3,
    3: 7,
    5: 2,
    23: 2,
    2141: 2,
    15132351674065319: 2,
}


def is_prime_u64(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 2^64.

    The first twelve prime bases suffice below this limit: Sorenson--Webster,
    Theorem 1.1, https://arxiv.org/abs/1509.00864, gives the first composite
    passing all twelve as 318665857834031151167461 > 2^64.
    """
    if n < 2:
        return False
    if n >= 1 << 64:
        raise ValueError("is_prime_u64 requires n < 2^64")
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False

    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2

    for a in small_primes:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _require_prime_factor(q: object, *, nested: bool) -> None:
    """Reject a Pocklington factor that has not been proved prime.

    The criterion applies to the prime factors of ``n - 1``. Grouping those
    primes into a composite, or supplying a boolean, makes the gcd condition
    check the wrong exponent. Factors below ``2^64`` use ``is_prime_u64``.
    The one larger factor in this contract is accepted only by re-running its
    own certificate. ``nested`` stops that re-run from calling itself.
    """
    if type(q) is int and 1 < q < (1 << 64) and is_prime_u64(q):
        return
    if not nested and q == LARGE_Q_FACTOR:
        verify_pocklington_prime(
            LARGE_Q_FACTOR,
            LARGE_Q_FACTOR_FACTORS,
            LARGE_Q_FACTOR_POCKLINGTON_WITNESSES,
            nested=True,
        )
        return
    _require(False, f"Pocklington factor {q} is not a proven prime")


def verify_pocklington_prime(
    n: int,
    factors: tuple[int, ...],
    witnesses: dict[int, int],
    *,
    nested: bool = False,
) -> None:
    """Verify primality from a complete prime factorization of n - 1.

    Every distinct factor has to be a proven prime. Composite factors are
    rejected in every optimization mode, even when a witness makes both
    Pocklington congruences hold.
    """
    _require(prod(factors) == n - 1, "factorization does not multiply to n - 1")
    for q in set(factors):
        _require_prime_factor(q, nested=nested)
        _require(q in witnesses, f"missing Pocklington witness for factor {q}")
        a = witnesses[q]
        _require(pow(a, n - 1, n) == 1, f"Fermat witness failed for factor {q}")
        _require(
            gcd(pow(a, (n - 1) // q, n) - 1, n) == 1,
            f"Pocklington gcd witness failed for factor {q}",
        )


@dataclass(frozen=True)
class ContractResult:
    n: int
    p: int
    q: int
    generator: int
    q_factorization: tuple[int, ...]
    p_prime_pocklington: bool
    p_minus_1_factorization: tuple[int, ...]
    g_pow_n_eq_one: bool
    g_pow_half_eq_minus_one: bool
    exact_order_n: bool
    result_json_checked: bool
    independent_verify_json_checked: bool
    independent_verify_status: str | None
    phi_window_domain_size: int
    merged_count: int | None
    collision_count: int | None
    injective: bool | None
    phi_image_sha256: str | None
    sorted_record_stream_sha256: str | None


def verify_arithmetic() -> tuple[bool, bool, bool]:
    _require(N == 2**30, "production order differs from 2^30")
    _require(P - 1 == N * Q, "production p - 1 differs from n * q")
    _require(Q == prod(Q_FACTORS), "q factorization does not multiply to q")
    _require(
        LARGE_Q_FACTOR - 1 == prod(LARGE_Q_FACTOR_FACTORS),
        "large q factor certificate has the wrong factorization",
    )
    for factor in set(Q_FACTORS) | set(LARGE_Q_FACTOR_FACTORS):
        if factor != LARGE_Q_FACTOR:
            _require(is_prime_u64(factor), f"composite certificate factor: {factor}")

    verify_pocklington_prime(
        LARGE_Q_FACTOR,
        LARGE_Q_FACTOR_FACTORS,
        LARGE_Q_FACTOR_POCKLINGTON_WITNESSES,
    )
    verify_pocklington_prime(P, (2,) * 30 + Q_FACTORS, P_POCKLINGTON_WITNESSES)

    g_pow_n = pow(G, N, P) == 1
    g_pow_half = pow(G, N // 2, P) == P - 1
    exact_order = g_pow_n and g_pow_half
    _require(exact_order, "generator does not have the required exact order")
    return g_pow_n, g_pow_half, exact_order


def certificate_integer(value: object, field_name: str) -> int:
    """Convert exact integer values without losing fractional JSON digits."""
    if isinstance(value, bool):
        raise ValueError(f"{field_name}: a boolean is not a certificate integer")
    if isinstance(value, float) and not value.is_integer():
        raise ValueError(f"{field_name}: certificate integers must be finite and integral")
    if isinstance(value, Decimal) and (
        not value.is_finite() or value != value.to_integral_value()
    ):
        raise ValueError(f"{field_name}: certificate integers must be finite and integral")
    return int(value)


def verify_result_json(
    path: Path | None,
) -> tuple[bool, int | None, int | None, bool | None, str | None, str | None]:
    if path is None:
        return False, None, None, None, None, None

    data = json.loads(path.read_text(), parse_float=Decimal)
    _require(certificate_integer(data["n"], "n") == N, "n differs from the production row")
    _require(certificate_integer(data["p"], "p") == P, "p differs from the production row")
    _require(certificate_integer(data["q"], "q") == Q, "q differs from the production row")
    _require(
        certificate_integer(data["generator"], "generator") == G,
        "generator differs from the production row",
    )
    _require(
        certificate_integer(data["domain_size"], "domain_size") == DOMAIN_SIZE,
        "incorrect half-window domain size",
    )
    _require(
        certificate_integer(data["merged_count"], "merged_count") == DOMAIN_SIZE,
        "incomplete merged record count",
    )
    _require(
        certificate_integer(data["collision_count"], "collision_count") == 0,
        "result contains a collision",
    )
    _require(data["injective"] is True, "result is not injective")
    _require(data["phi_image_sha256"] == PHI_IMAGE_SHA256, "Phi image hash does not match")
    _require(
        data["sorted_record_stream_sha256"] == SORTED_RECORD_STREAM_SHA256,
        "sorted record stream hash does not match",
    )

    return (
        True,
        certificate_integer(data["merged_count"], "merged_count"),
        certificate_integer(data["collision_count"], "collision_count"),
        bool(data["injective"]),
        str(data["phi_image_sha256"]),
        str(data["sorted_record_stream_sha256"]),
    )


def verify_independent_json(path: Path | None) -> tuple[bool, str | None]:
    if path is None:
        return False, None

    data = json.loads(path.read_text(), parse_float=Decimal)
    _require(data["status"] == "verified", "independent verifier did not report verified")
    _require(data["mismatches"] == {}, "independent verifier reported mismatches")
    _require(certificate_integer(data["n"], "n") == N, "n differs from the production row")
    _require(certificate_integer(data["p"], "p") == P, "p differs from the production row")
    _require(certificate_integer(data["q"], "q") == Q, "q differs from the production row")
    _require(
        certificate_integer(data["generator"], "generator") == G,
        "generator differs from the production row",
    )
    _require(
        certificate_integer(data["domain_size"], "domain_size") == DOMAIN_SIZE,
        "incorrect half-window domain size",
    )
    _require(
        certificate_integer(data["chunk_records_sum"], "chunk_records_sum") == DOMAIN_SIZE,
        "incomplete chunk record count",
    )

    recomputed = data["recomputed"]
    expected = data["expected"]
    for section, summary in (("recomputed", recomputed), ("expected", expected)):
        _require(
            certificate_integer(summary["merged_count"], f"{section}.merged_count") == DOMAIN_SIZE,
            f"{section}: incomplete merged record count",
        )
        _require(
            certificate_integer(summary["collision_count"], f"{section}.collision_count") == 0,
            f"{section}: report contains a collision",
        )
    _require(recomputed == expected, "recomputed and expected summaries differ")
    _require(recomputed["first_collision"] is None, "recomputed report contains a first collision")
    _require(recomputed["injective"] is True, "recomputed report is not injective")
    _require(recomputed["phi_image_sha256"] == PHI_IMAGE_SHA256, "Phi image hash does not match")
    _require(
        recomputed["sorted_record_stream_sha256"] == SORTED_RECORD_STREAM_SHA256,
        "sorted record stream hash does not match",
    )
    return True, str(data["status"])


def run(result_json: Path | None, verify_json: Path | None) -> ContractResult:
    g_pow_n, g_pow_half, exact_order = verify_arithmetic()
    (
        result_checked,
        merged_count,
        collision_count,
        injective,
        phi_hash,
        stream_hash,
    ) = verify_result_json(result_json)
    independent_checked, independent_status = verify_independent_json(verify_json)
    return ContractResult(
        n=N,
        p=P,
        q=Q,
        generator=G,
        q_factorization=Q_FACTORS,
        p_prime_pocklington=True,
        p_minus_1_factorization=(2,) * 30 + Q_FACTORS,
        g_pow_n_eq_one=g_pow_n,
        g_pow_half_eq_minus_one=g_pow_half,
        exact_order_n=exact_order,
        result_json_checked=result_checked,
        independent_verify_json_checked=independent_checked,
        independent_verify_status=independent_status,
        phi_window_domain_size=DOMAIN_SIZE,
        merged_count=merged_count,
        collision_count=collision_count,
        injective=injective,
        phi_image_sha256=phi_hash,
        sorted_record_stream_sha256=stream_hash,
    )


def main() -> None:
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument(
        "--result-json",
        type=Path,
        help="Optional release result JSON to check against the arithmetic row.",
    )
    parser.add_argument(
        "--verify-json",
        type=Path,
        help="Optional independent verifier JSON to check against the arithmetic row.",
    )
    args = parser.parse_args()
    try:
        if (args.result_json is not None and args.verify_json is not None
                and args.result_json.samefile(args.verify_json)):
            parser.error("--result-json and --verify-json must be different "
                         "files for independent verification")
        result = run(args.result_json, args.verify_json)
    except (KeyError, OSError, TypeError, ValueError) as error:
        raise SystemExit(f"invalid contract JSON: {error}") from None
    print(json.dumps(asdict(result), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
