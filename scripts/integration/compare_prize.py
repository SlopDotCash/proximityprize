#!/usr/bin/env python3
"""Compare exact companion score metadata and proof trees without checking out untrusted code.

Use a local clone of proximity-prize/proximity-prize, with fetched pull refs.
Example: python3 scripts/integration/compare_prize.py /tmp/prize HEAD prs/762 prs/763
Only the independent verifier can certify a candidate. This checks spot-check
arithmetic and Git provenance, never the extractor or winning-set proof.
"""

import argparse
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

TRACKS = {
    "SubmissionLower": 2**18,
    "SubmissionUpper": 2**18,
    "SubmissionBinaryLower": 2**21,
    "SubmissionBinaryUpper": 2**21,
}


def score_holds(numerator, denominator, bits, lower):
    """Raise (1 - δ)^128 against 2^(-bits/100) to the 100th power."""
    lhs = (denominator - numerator) ** 12800 << bits
    rhs = denominator**12800
    return lhs <= rhs if lower else lhs >= rhs


def next_grid(n, bits, lower):
    """Find the least lower or greatest upper grid index meeting the score alone."""
    if bits == 0:
        return 0
    lo, hi = 0, n
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if score_holds(mid, n, bits, lower) == lower:
            hi = mid
        else:
            lo = mid
    return hi if lower else lo


def parse_claim(score, claim, n, lower):
    """Read the two challenge text files and compute the next centibit boundary."""
    # A metadata file committed with CRLF endings carries the same
    # digits; stripping only "\n" left the "\r" to fail the digit
    # check below as an invalid score or claim.
    score = score.removeprefix("\ufeff").removesuffix("\n").removesuffix("\r")
    claim = claim.removeprefix("\ufeff").removesuffix("\n").removesuffix("\r")
    decimal = r"(?:0|[1-9][0-9]{0,79})"
    if not re.fullmatch(decimal, score) or int(score) > 100000:
        raise ValueError("invalid score")
    bits = int(score)
    # The claim terms get a tighter bound than the score spelling:
    # score_holds raises (denominator - numerator) to the 12800th
    # power, so an 80-digit radius from an untrusted candidate tree
    # forces a million-digit exponentiation in what is meant to be a
    # spot check. The tracks have n <= 2**21 and submitted radii use
    # denominators up to 268435456, so twelve digits per term is
    # orders of magnitude of headroom.
    claim_decimal = r"(?:0|[1-9][0-9]{0,11})"
    if not re.fullmatch(
            claim_decimal + ("/" + claim_decimal if lower else ""), claim):
        raise ValueError("invalid radius or unsafe index")
    p, q = map(int, claim.split("/")) if lower else (int(claim), n)
    if not 0 < p * n < q * (n // 2 + 1):
        raise ValueError("radius outside the open admissible interval")
    if not score_holds(p, q, bits, lower):
        raise ValueError("spot-check inequality fails")
    next_bits = bits + (1 if lower else -1)
    if next_bits < 0:
        raise ValueError("zero upper score cannot be improved")
    result = {"centibits": bits, "claim": claim, "next_centibits": next_bits}
    if lower:
        result["agreements"] = n - p * n // q
        # For radius just above the exact boundary, ceil(n * (1 - δ))
        # can still round up by one. The floor is the required number of errors.
        j = next_grid(n, next_bits, True)
        at_boundary = ((n - j) ** 12800 << next_bits) == n**12800
        hits = n - j + int(not at_boundary)
        # A lower radius must be strictly below minimum relative distance.
        result["next_agreements"] = hits if hits >= n // 2 else None
    else:
        index = min(n // 2, next_grid(n, next_bits, False))
        result["next_max_unsafe_index"] = index or None
    return result


def compare(repository, refs):
    if len(refs) < 2:
        # Promoted ref plus at least one candidate: with only the base the
        # report carried an empty comparisons list and still exited 0.
        raise ValueError(
            "supply at least two refs: the promoted commit and a candidate")

    def git(*args):
        return subprocess.check_output(
            ["git", "-C", str(repository), *args]).decode(errors="backslashreplace")

    def tree(revision, directory):
        listing = git("ls-tree", "-r", "-z", revision, "--", directory).split("\0")
        return {name: (info.split()[0], info.split()[2])
                for item in listing if item
                for info, name in [item.split("\t", 1)]}

    def claim_at(rev, track, files):
        lower = track.endswith("Lower")
        folder = f"ProximityPrize/{track}/"

        def read(filename):
            mode, oid = files[folder + filename]
            if mode not in ("100644", "100755"):
                raise ValueError(f"metadata file {filename} is not a regular file")
            if int(git("cat-file", "-s", oid)) > 256:
                raise ValueError(f"oversized metadata file {filename}")
            return git("cat-file", "blob", oid)

        result = parse_claim(read("score.txt"), read("radius.txt" if lower else "unsafe-index.txt"),
                             TRACKS[track], lower)
        solution_mode, solution_oid = files[folder + "Solution.lean"]
        if solution_mode not in ("100644", "100755"):
            raise ValueError("Solution.lean is not a regular file")
        result["solution_blob"] = solution_oid
        result["tree"] = git("rev-parse", rev + ":" + folder.rstrip("/")).strip()
        return result

    commits = [git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").strip()
               for ref in refs]
    if len(set(commits)) != len(commits):
        raise ValueError("supply each commit only once")
    base = commits[0]
    roots = {f"ProximityPrize/{track}/": track for track in TRACKS}
    baseline = tree(base, "ProximityPrize")
    promoted = {track: claim_at(base, track, baseline) for track in TRACKS}
    rows, changes = [], []
    for ref, rev in zip(refs[1:], commits[1:]):
        ancestor = git("merge-base", base, rev).strip()
        diff = git("diff", "--no-ext-diff", "--no-renames", "--name-only",
                   "-z", ancestor, rev, "--").split("\0")
        paths = {name for name in diff if name}
        tracks = {}
        modules = set()
        for folder, track in roots.items():
            if not any(name.startswith(folder) for name in paths):
                continue
            files = tree(rev, folder)
            candidate = claim_at(rev, track, files)
            delta = candidate["centibits"] - promoted[track]["centibits"]
            candidate["gain"] = delta if track.endswith("Lower") else -delta
            tracks[track] = candidate
            modules.update(oid for file, (mode, oid) in files.items()
                           if file in paths and file.endswith(".lean")
                           and mode in ("100644", "100755"))
        changes.append(modules)
        rows.append({"ref": ref, "revision": rev, "merge_base": ancestor,
                     "changed_paths": len(paths), "claims": tracks,
                     "outside_tracks": sorted(f for f in paths if not f.startswith(tuple(roots)))})
    existing = {oid for mode, oid in baseline.values()
                if mode in ("100644", "100755")}
    freq = Counter(oid for group in changes for oid in group)
    for row, group in zip(rows, changes):
        row["unique_lean_blobs"] = sum(freq[oid] == 1 for oid in group - existing)
    return {"scope": "Metadata and Git objects only. Lean proofs and verifier status unchecked.",
            "base": base, "base_claims": promoted, "comparisons": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("refs", nargs="+", help="promoted commit followed by candidate refs")
    args = parser.parse_args()
    try:
        print(json.dumps(compare(args.repository, args.refs), indent=2))
    except (ValueError, KeyError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
