"""Replay A=727650000 terminal estimates with the older partition generator.

Use Python 3.12. All parameter splits are taken before minimizing over sites.
"""

from base64 import b64decode
from collections import Counter
from itertools import groupby, product
from json import loads
from lzma import decompress

import probe_mca_half_edge as edge
import probe_mca_polar_deletion as deletion
import probe_mca_polar_terminal as terminal

if not __debug__:
    raise RuntimeError("Assertions required")

A = 727_650_000
COUNTS = (809, 1812, 3919, 6329, 13570, 14207, 16907, 47, 28, 4)


def freeze(x):
    return tuple(map(freeze, x)) if isinstance(x, list) else x


def patch():
    groups = freeze(loads(decompress(b64decode(DATA))))
    assert all(len(g) == len(dict(g)) for g in groups)
    assert len(groups) == len(COUNTS)
    return {w: dict(group) for w, group in enumerate(groups, 3)}


def rows(p):
    for key, parts, choice in p.records():
        tests = choice.items() if isinstance(choice, dict) else [(None, choice)]
        for uv, test in tests:
            yield key, parts, uv, test


def expand(p, key, parts, uv, old, edit):
    """Refinements are global. Exhaust the entire split before accepting it."""
    w, d, l, t, j, a = key
    if type(edit) is int:
        P, b, *rest = old
        edit = (P, b + edit, *rest)
    if edit is None or edit == "R" or edit[0] not in ("p", "u", "t"):
        yield key, parts, uv, edit
        return
    tag, children = edit
    if tag == "p":
        assert j and parts
        for part, child in zip(parts, children, strict=True):
            yield from expand(p, key, (part,), uv, old, child)
    elif tag == "u":
        assert uv is None
        for expected, (dims, child) in zip(
            p.maxima(w, l, j, True, True), children, strict=True
        ):
            assert dims == expected
            yield from expand(p, key, parts, dims, old, child)
    else:
        assert (t, j, a) == (0, 0, 0) and not parts and uv is None
        for expected, (v, child) in zip(range(d, d + w + 1), children, strict=True):
            assert v == expected
            yield from expand(p, (w, d, l, v, 0, 0), parts, uv, old, child)


def shifted(p, key, parts, uv, cert):
    w, d, l, t, j, a = key
    P, b, u, e, s, (alpha, beta, rho) = cert
    ((first, last),) = parts
    m = first[0]
    assert first == (m, 2) and last == (3, 5) and m in (1, 2) and j == 3
    assert w in (7, 8) and 18 + 2 * m + a <= d and 21 + 2 * m + a <= t
    assert b > u > e >= 0 and s > 0 and rho == 0 and min(alpha, beta) >= 0
    assert 4 * beta <= 3000000 and (u - e) * alpha <= (m * (u - e) - s) * 1000000
    points = p.quadratic_credits(w, d, a, m, alpha, beta)
    for v in [uv] if uv else p.maxima(w, l, j, bool(P[5]), bool(P[6])):
        for C, K, M, loss in p.corners(key[:3], t, *v, P):
            assert 0 < u * M <= K
            base = (
                M * (b * A - e * (A - p.D) - 2 * s * p.D) + (K - u * M) * a * p.D - loss
            )
            for z, i, g in product(range(3), range(a + 1), range(w + d + 1)):
                q = b - u * i - e * (g - i) - s * z
                assert q > g
                value = (
                    base
                    + (K - e * M) * points[z, g - i]
                    + p.n * (p.total(C, q - g) - p.total(P, q))
                )
                yield value // (M * (b - e))


def resultants():
    import probe_mca_double_quintic as q
    import probe_mca_simple_resultant as s

    # In each normalized comparison A occurs with coefficient one.
    assert q.A == s.A == 727690000
    assert all((p.k + 4) * (p.HEIGHT - 1) > p.n - A for p in (q, s))
    proof = {(k, ((2, 5),)): v - (q.A - A) for k, v in q.double_checks().items()}
    proof.update(
        {(k, ((1, k[1] - 3),)): v - (s.A - A) for k, v in s.simple_checks().items()}
    )
    assert len(proof) == 9 and min(proof.values()) > 0
    return proof


def replay():
    p = terminal
    assert A == deletion.A == edge.A
    assert p.HEIGHTS == tuple(deletion.heights) and p.LIMITS == tuple(deletion.final)
    p.controls()
    half_edge = edge.verify()
    changes = patch()
    proof = resultants()
    total = Counter()
    for w, group in groupby(rows(p), lambda r: r[0][0]):
        edits = changes.pop(w)
        stats = Counter()
        triples = set()
        minimum = (10**50,)
        slack = p.B * 10000

        def price(w, d, l, P):
            nonlocal slack
            cost = p.terminal_cost(w, d, l, P, agreements=A)
            slack = min(slack, (435 * w + 17 * d) * p.B - 10000 * cost)
            assert slack > 0 and cost > 0
            return cost

        for i, row in enumerate(group):
            triples.add(row[0][:3])
            stats["inputs"] += 1
            changed = i in edits
            if changed:
                stats["edits"] += 1
            for key, parts, uv, test in expand(p, *row, edits.pop(i, row[-1])):
                _, d, l, t, j, a = key
                if test is None:
                    assert len(parts) == 1
                    floor = proof[key, parts[0]]
                    stats["existing"] += 1
                elif test == "R":
                    assert key == (5, 14, 1, t, 2, 0) and t in (17, 18) and uv is None
                    kind = {(((2, 6),),): "6", (((1, 2), (2, 5)),): "25"}[parts]
                    floor, states = half_edge[int(kind[-1]), t]
                    assert states > 0
                    stats.update(R=1, R_states=states)
                else:
                    mark = test[0] == "q"
                    P = test[1][0] if mark else test[0]
                    if uv:
                        assert P[5] and P[6] and uv in p.maxima(w, l, j, True, True)
                    price(w, d, l, P)
                    if mark:
                        vals = list(shifted(p, key, parts, uv, test[1]))
                        dims = (
                            1 if uv else len(p.maxima(w, l, j, bool(P[5]), bool(P[6])))
                        )
                        assert len(vals) == dims * 6 * (a + 1) * (w + d + 1)
                        stats.update(Q=1, Q_tests=len(vals))
                    else:
                        vals = list(p.evaluate(key, parts, test, uv, agreements=A))
                        stats.update(ordinary=1, tests=len(vals), parts=len(parts))
                    floor = min(vals)
                assert floor > 0, (w, i, key, uv, floor)
                minimum = min(minimum, (floor, i, key))
        assert not edits and stats["inputs"] == COUNTS[w - 3]
        stats["triples"] = len(triples)
        print(w, dict(stats), "min", minimum, "slack", slack, flush=True)
        total.update(stats)
        p.total.cache_clear()
    assert not changes and total["triples"] == 414 and total["edits"] == 2612
    assert (total["existing"], total["R"], total["Q"]) == (10, 4, 41)
    print("PASS", dict(total))


# Compressed JSON of replacements, indexed by the original enumeration.
DATA = (
    "/Td6WFoAAATm1rRGAgAhARYAAAB0L+Wj4bf9V4pdAC3oCIcC4/sK6AF9kDAsl6XJxK+hPlIHK1YxWygDqa2bumUdXLWcC0tz"
    "1en8wMIUNQMbVY5fpGUlE/+xRoH7AO9iCzXc5ZZwFJzvGr96ei/+TWapoiNmHKe8RL77ZLO3dNSNnWDrtiIgBe24VoXfWHqu"
    "todUqZ1KNVU6m4rWZeFXXQaigd9efiCyGr7yEDHD1eEn18piEk0s3Vniob5udXVZ0rKI5m1NexgR35oagJCLFyWhm/a6D+Sf"
    "9dmRXcAK48ahvORb8ioIypcQ9DwBsxf9HT/9/fslABa0wYzlTWXGnmpjc4Cwk5o6VY8Kz2GfjgZQnyd+YX5XvkC2bM4mW9nE"
    "E2rV/dIpUEF01hlQkncui91rup7hrRxRXX33FpdlgO8qvsKNexz3NuhMQCRK6ILpnZHD9Na6xUJYj0kxosqyGZgaRq8IwVFx"
    "7fpp7bq77KKWXj6gQE/7wFSTswAPxzn0WJUtqgPgafSdx0sheZ12mIU1g25srZyxVhnq+yemrRwD4o41mHRF80V8Icb/RmMb"
    "7jBa9PLu3iyrj4m1/hsVY0ZDmvQcizEgX1SH7tDpLbeLOyUS0vPi8atC3gjiz3jFHgVAoQXEMll1+weHktV2xfkW2AEq0cUq"
    "vHjvtz738/YgCYUxBhpPZ9Ji7ZogY/XNxgGfZ03h//sKFvI2MxY0/v1HFw+7zWol0InzpbihS3JEo7bz04BV2utZNLZPIN4p"
    "okJkvUQLemDZqWkTLHPLut5JrRjP0xg1MazvdGFHsKKiIef63b3qScxApuDAUsTVAmPWX3Jm3OM+3znRx0g7yKQW1gIYoNCv"
    "7OxtFvpiBdU8XwJuTKXv6rm9TnA9wCQq+wYwd2RmGu1mT7DXScc1NUr5E1hKWjPK1DKB2iXBWHql5n6AIdK/7JuP51q62mVJ"
    "z4Q2mPM4sqhFgBCBSinRwPoeZKDq3N4y1+Xr/o9f+EjnxuhfR7Bog2Li/wj8weoaQKDdrMpemFs2fd1rWif5M7TiYymaC8SV"
    "qJnci736eR/4iWrNGWiEmo55++LNxKiWsfgMYa676zytGz4vXSdNGD/hFsAsyrGaPg/xvHtWEtYFWeUD8n4Z2zvrKnIvlWg5"
    "pwyKE2pFAQGtBLLpTIO+EQR0jv7svJumOyjr3i4ADFSJpVnSQsC8VRi3C71vnSyef73lfh775I6FoU9eWcWDYYW8BGJHD71m"
    "hwKyqHIOe8aJvVweKZ/nflkWvNngAFEyEZGycaXXE9HQQewa5KnSQKTGEEZwWsGlZhkc6bIXDAljR6wBrvFzLZeDW/Z6FDnE"
    "RPnNfS8nVoYaXepoAN89157wU2iHnDrGqlgtMjZwCBXeVmgWT7XCm/VNH2SCSsUh71pKbqm0LfY8uqMZLwRAE5XNvuTjAqsR"
    "DRD2Jvxh5NRMSFDTzvxWiStEActp+56z71KMRVqkesLXHCXJCymgp+rl1bwVAicfLFdGnURtvksH0cBov0k47MOWBwW/mp+X"
    "j7LCtY4jTpUfsyJQjc8CcjIQlogij9pmeLb/OIrV2hY8hdpsS6Mygr7tnUN9Hjx7fEWVtiJo8UV8Rz8d6BvH8QnhBnuuNoxr"
    "ynSnEtx7AwyyotZvvZo4aVLMn1xVjzFsThNpxzXT4iL/HlP/aMLBZZWP3TXUlEw/aSZGxy+Pef75tShHlVaqkT3QT0IHQzXD"
    "CYfKDJxmNmf+A3nYOww/vLukn+SGbw7D0jXJNv8kXNOHp35AgjAJhIG7KfkZRLZZI5J2qu4NhuNjiPhe3BVk/UtQ1ZSxG5ew"
    "tNwDJgtmfutrLKtj8in/5OxIIBdgD9M5h4WUOVw7dTN25WowzYsyfNmeLoyPQ2a8I5fIvHEx2jfgAOVcE/2myobPMAOKWUCE"
    "YamwVDguRv+0dfuLSq8+HVj/XOMDjQpxjF99GpM2v0MCWIuj4DBXDO5RUHPdHi/yuJs/ItOpXYVxkY4EmPGAy7k4rYCiTnjv"
    "TRuPWjCR/pd6xeNAd+9YnLFd4qL4i40HQiKuJLDU/bk1SF9w+fwiRSPY3CtyjeFAgnc8FTsng8oA+BSBV1lxauKv5VKaqT2T"
    "Gp4jYT8TBcQ6SHuw7mKsHdAIQN/JUYImYdsNzztHyPNCnYV3nShq31y+DJ/XLXmM18o5HmxmZU7f5KKM5YC9qFwGVr1IHutq"
    "YTTbXns2HdSwT/xEtbj8vFp4OWc7rEm5AUTad01dsYyhYExdSuqw7Ll3LEk3UZA0q8YJyt4nV9P/1yksCvQyZ886lhyTXsDK"
    "JzCzm78qPy5gRwLoiSCNMCYo7RQ1i/So6r8GL3Ovp0to5QFbFf6f7q9n+PyuTx5O2bGh/kfOtp9g5P3F+d5KOpzUjaWdsMRA"
    "pOiO+PQ65l5VGofSHja7bOGn1ebOv9rOQV8DJLcUdRnzfw6C39aH3WzOr9firPCvYgivRv1F+/zzNZ6r33veDEt9ObC+yFc/"
    "0I/3m5yzGX94hMHQmeSKKu77cwds5E8SnYfoEDYYskqOwxCsfEohulhKk9KIThJWj6C/RCOe7ZvmpLOeYe1whaiABWN+hJNc"
    "2Rm6idatnr3hdDNZKo/52UFBj13r17g2pJl+Wl1WyewxF2Dw+NWuMNMjo5Cbb4qjAzHOxrRVmI4kf7SRFagT/284eVcolKH+"
    "WYRu5ZOb2lpnAI215y7AK2wqQHQlLCIWXh0fXAISXZfcrHWmOpt7AkGMem9fmxCqifDfCig0eeKqHtuUCEkvzP2q0sgOUb0h"
    "YSURBT432RLlRhRQDFi4baLPlSKOa/J7dH7fLhyqVxaGQwgVwdTg/lxYE03MgUdl087T7RFvJx9Py9DukfpM4U83oFG1l0kK"
    "PBO9RbnfJbcuSYalQisScQeJ2AUgYwgAFjmiH4IGKv72EYXndyzZQLuvep87hh4B2aEX5HcdpXLWqT2Ld6YPeKwR72T5oyG3"
    "cRTkROXcJK3hj79ueHMSGH8FYdSGPstXuKsQgZXnxjzaaKEGn2QducZA4nkOlQ8UJ2Oa+5fK79sTWoJOexT03lhOhsk4WGSh"
    "sammO1k/rAVDiJMNPFMKADlvi2dO0yyhCfDnEuHKqIQhljfTYYtkdP5FqjCWH50NRJ3pl3GQjoS4t+4ygWC3FgCbBTktSIKe"
    "rB9QMaPsOSxQiCc8clrKlXohGgOYR++8ee7qLam1xGmTDfsZ2FUAValbiHr8ZBplAk40Nujd87h5nCMeyKITSw8I3LpiNUCW"
    "lxPyhAbo+XgBITKCQeNdkTDwWSPrtHyfgV7mNwUoOIFbq1eX1FkfeOHz9u5jeIHgY/H0kNRH4RNDigctbDTmDS5TyKVaDkVq"
    "FDwA4Ch2Jv4POMz4NL6Tsn4MQbNxUlEpTeugzNuSjcSLerveaqLV1319H5NBphpzej+FRFnuB5x+cE5bvRRUzTsCmm4+XWXy"
    "SM3+KRQimMGUAXo2tljmvi3wlTs/DAZ4WmBSMwwJajyinhksX2ZghCNVKTj3tbQlCWdXjwXYJt5CxNhjOAgrRQlB9boJHsr1"
    "RGbz48KUnYQZFkggfvxS0MmiAiRrMc0J9hW/LeYBADeiOL09J1UXmfIuhLC0psvXJYIGHF+PJKQaGsKG6RMz2Dd3Ay5KFsVC"
    "olWDBIitV72bIKR3aR9kLF7QupcR7G0+sQl2CX/XfuE1AH3iz6mO7kCX+ymob3FihXo+80VKCcvRXSDKFm3ew2igbA4POM+K"
    "DfCSEdZIboMDWR3l2DLL8Bf/BkjlqNIGEF+PFnKl2Am5gO1274bJu/S4ftKZWdYrwTn5BuoGdgW6yZVE/kTWVHz703cp7Ly8"
    "r2XWOW3zcM8UP9CBVYbf1xGrPHPSf3hHV5Kk/w0lFzK0MtClVSBeidudHjnFpn4QRpYe8ZIdl5xiiBfbBhVtbSnuWcJwfJh0"
    "6JrUZF8WzadhCU0sGRSaDTJGqDCEaE9yB7B+fxAN2RaX15Kq02bMaDCGgYh1efTttU8GLv2849o33A8ST1hbc9Z0Stp+xmNX"
    "J0ZvEN0l5bZYroNrGHBUpVf1bvyCbJvaKmTbptXaAW+X9bNWvuw7DyW7V5XJ413dg1wxwL0WYoOh+LtrtxEErwKYgcfSUjE5"
    "fhiLnaACF8o1eBMd27eW4VXhVpbr7FkffSaMWBDsCV6sdxRzd+yE254HtYWpIvmDbdPdH6DabHLf4fcSRsRRxycnOJDHxBU3"
    "KTZclRvx92rt2wC6ZZxCDUTAgsVyZ3GlkLU8w1N0KWTHJdmKBxy+MCxBVSKJ4QcSGU4Nfx/84U2KuuY1ElS+Mp4me4+wQyPM"
    "oBwW0x+LAmUD6iN3/VrwEq5Gh+4GM6OEoGdBu4pZOjcOfDv03XP3WtKSKp0QeFEOhB5TXK2lFmbBYs1dy4283hntmCq9QES2"
    "vxIlet7Dvg8576Or0S70UBSpg/4rdsAN+1Jwl73azpYwHi40Rv4G18pIUs7vWOC6MJ/e0p+WCDXW4W37KmaH0mReRRmDpgbz"
    "BHrBFKJmVRf1J5zmEe8G2bCEBk8jiZHeRt5tHXy/FwXYdMrwCVsqJ75T1Ye3de5Uk2dYKn63zGSJE0Sh8T1HKlg1fx/+6sIu"
    "RTaKjn4iVSk19PxbLGjjD/2AZdwkYfwZ7hsq3jd2SrWxzmXfLesKY3MdUz96glpOVGPDxeTPK5JVh5/IkqSzPLrWpGOFafOG"
    "WWnS2MyEVZJpXiO3Tf1Lnhjr0NonBAlRTTWRYD++yk6Yaw+nh8J+PH1CV5lFzAF5UVfQOTzoZrILintqDiVA6JVEO0ucS2de"
    "Pm/dWkgqha/6gpUrXuSRwzAeZeb4lXr+i6p7GSx2SNKdyw5+tAq0k0MvIh4Y3CtholYBy7+DYH7SP2VQRpfrM2Sy6MmpA1ee"
    "xSdB8pi3e8MwzGlV+At1wSywHndcYlmLN0UUx21NScHtANzNFu8BprCKW4oS/760S59RdiiME4YvuX5vFgzpau8uV3WRJcFG"
    "U+/z4QjpN5427a9T6/7Ulz1cIcCev7DVQooUCrkQabsLeKepWHX+qujalilF395MkB8n4vmStnqUP1kwzI/wh6fqQhwMXhWl"
    "SnWWSXxTNGAhlf5njUM3MNaOe3FWDsFmziVAA+aRaGkiQz+RMo8vBU7xArK+Niy3A8oYrQPTfwuZMZZF2QeiwZFyeZUWbFHl"
    "sj/7cyCeWb4uO6htsLlK7nxsovUTNvxMe5hxwLd5Eisq7Vf7uPzskiA9OQD0ey/ZiJ5He+kx2Vw2cVMBibN/2d99vRXA7dOI"
    "ZEM4eJHiIPHgN1HfKKVhr0k0gJeLlUBjFk/fGM8YdeQM+THEDsO1GYcwiqS7N82VrjbOnQRczRbgt7zkTTveEd/3DOSWJ7r2"
    "lIzvAkjXf8GjM8bkJSr6zUvKXafQMtLZSGVR7f/eSaQQHwnrHXbZZ7IZIQqZhDyuL2Na4dZk6VFeeWp/6zIZ+MHkk3rMvSXe"
    "8ENYBPJY4yR6ZvMccqY4wFlhSLGxsB+3Ca9dX9MS8Diqf5hZ0J91hgGsCWkzm+STQBffDWGK9302nEG9Dh66L4DnG8g4P/5z"
    "0xwUzIGgvElEBV21VhHZ5veSA9Cg9I1s9uKHr1VStBWxCUNvNmhg1RosbQjO1f+Q/Suo5+MRAP2dbKZxBW6Slq9gSfgPqxPx"
    "hrDdbNqMJ1sBdnzaCqLTGePW/dddxIZm8LL+PhZv/lsgZFXNgIWr5ujlHKfdrAGlLGeOfBKlEooAtwwueG3OVnpFzLaPkyNY"
    "9F+cFKCPh1TmkmAhBS5OrJI3H3YlJzPxRbdihCi5G1PH9DxoXNnC9KYOdO3r5jfOiw7ic0V3CzmEkD4wyUpOFW6JagXh0NH9"
    "QS4MtNF3KZ4Q2lHsQPKaEXpnScnBzRZsOGd32jGyf6GBRd7yB9/P+2KZUH4xF6CZ46+JnPADgUS6IJwqXntx4ExnwYxeAw8i"
    "zGq5ZU13Ej+L1QWkdEJFVoLSOyyaZ1JEj+NRg/i937ZnGClMCrZSSYLfaCNQfcgV2tJEFhvx89nwRqcT8xnXj71nZB+vZhGC"
    "Qx7hgUpCuxBRbnQvgDuhalh7UQmJ43oCJ/akGSzYyCw1Mn7IJ7zU1OSB4SaX6vd4nfSttz1AkXsz6oHt3bGcwmtOnE4vPWNw"
    "H5vig3AlYmwKHLa5o9PtuMQ7q3gK2MXDsIwU7oND5WWiSBPmlMKPW7iH0kJUISt6Lk+wS1oSBKEJJYBVyDpKnVqbisXpDqGp"
    "4+S/XUnpiAgnzZR5k6m043GPyDWyLhL0i6JWziXUN6ggRf5qH9L0apdCgKPfS6oFay6ppEMF359sETeJAz02Wd4Q2kIsLJOo"
    "UG6go9iAzCvWSli2dHcWddwLRCPLY7ELCWGD+3pzuPSANXOxhaUQLwQFFqwvHvodoDvNVWOTAPbS706Ux8gSU27V4rBF8vK/"
    "RvJFunyWwq8XHAUUFQDkUYsde/aQrG1KjWqpl1KsGqmjsIp+P9SFayfSqsyfxk/J45S9q2KOnAjrpTYYTEdmEFMLXTVi4c0h"
    "bVMnBKlWO0Kdm3L1HGllEomrP1G0i3hrMFmTqVbA9R/4RUmlbCXKYhSEZPusf5pPPk5PdQIgGLtxBeHnKebOW0S8w3gO3z0m"
    "y3lB/tNnoI/J7ehQks3Vwc/oiOJV+34v4clZ2sFVgatMgtaVx1E/noSDgGiBIJjJ/7o3R+fvNYxU+ZDoDLARdmj1nxOkvUqU"
    "35rUOWmmDGxtMugy//CY8HAHdGgpUb0Ryt68b3c0FjOAwbpT/9J1S+y2QV5lDTrBg3516WfQ3yaagJ1DbZGb86yBFO099DDI"
    "gtqC8TD9LnSARih9SmxcwfUcywxnGvhYmzY1i2QBRYktj1m8MlyTqniWjHZjsAsAnh9dhUx0x6QpsmPrgpX147w6S9HEliIl"
    "mYe0NoXr1SvkFflede0X1AqMfXug9x8HxkXDeTGKrJwhoIQiqDmhcn4LqVWJUqXBrwgbe9WMdmiR7oGZTeLdv39b/4JNtAm+"
    "g2iwnQ2Hh9AiUYfY9GFT4FOW9afYoioI2f9BxivKWD8sxBkNzsNGw1OAdaaCcsp3Ci1ABSGRvWDwM5N8LB/OEqmnwN3IgI6J"
    "QnOrLGUa71PFq/Fd4WytR5RSKZcdHlN2w7u9EWjqeRtdrAspXMT5KA54Di6/Q4AM5EHMlYqm4v4lkwQHu/Qumr/OD4AjX6rS"
    "qMTTbZX3n38tC42fZcxtiZPGOS2meGhJctmRM8vv2yGXgQOySWV4VI7wWomQhcOgQ+DYXkPYZjGwO2405gdE+hJOsr7TlaBv"
    "u0ihj2OYoltAuF1zAVptOP/4WNcS4KWyuzi5/wkYSmwar56FFxnf+K0qPjKUKfRSxXIQV3OEsf/dBia0soyG9BjjLjsc596l"
    "cDYG5QbkouQm3U/SSehRW7MnXxytKkkQ3zYVlEmgkDF5kjpCWlXacVrYlixrZJQr1pwDfn441mKxbXPQiwIOtq/ClUttOGex"
    "k5VJlHLAAxvOqjGzCoh1BxVrnn2RNGEJHkO5eozv3GlfZEo35hecDlSyk/q7XaTeMiC/sLtYRux9kZZt7PEYczpr1Y6IY8ex"
    "IPrE8xRR6bEdWmgGfWcsNPD62oSe8uWodXN+Tb7u+EdNHztOKQGEQrJPuDPHsh1D82Wew3/jPordCNi/l+C4lAXAltVayXf4"
    "UeSQlVKRVCcJv6Pz1/ODgh3+rHppAt9etyPPkLEQTUxa5aCNOhI4Ye6hKcI/ERRWrQe3BXI53t96GBOTPl/l/tf3YPflaTIp"
    "w2+RP5ReJ1AFgYEH0he8RVqOS6BcIEc8tNhaacjPDtHO/Vk7Zhf9h7vk5hfSc45rDc1CBXNRKKXazZHfWcdcyVQ1ZIZZOGfd"
    "UW3CI6Rvs5yMPIcrMwwUQBEm9Nk+PNczhO7/sxbKNwEaCtYWTvpYZLKu2sYqrRIAD1JaGvDYtfouMswQP7d0TdtzsVd2MSNi"
    "kUSnvH6rNoMreBTmqyFHnoQH77R+KFh71GYik1FeuI3CZ9vr4xbRlIs6GmfbApXxtmGCcvHJBDHy+92ok5cr3BVWTB7nobV0"
    "LQHjD5BSRXEbefl0rQQPrQUPvHtrnbO0uhg/LWnc65U6lIKWh0zhqdoPHQLp9JXCNQNKA8dJg1qEl5IIeF/DqHBDO5q7Bmys"
    "CUzVJFQmTx2qu3mgyJYfynWRg4lHZMS+dDMxsX0Lpqc0g97QwU7GORE2tiavBDQcWfmdcKAwbrztvqfCWcYdmXKqbUurZWhP"
    "ygAsrs4BToHo5USHJG9FONaaMNgFxkHAhu2nQVnvw3zWrWYTMuLRpCFbZ3XvCzcjXPQFVMrs98OM9BCfpuqdu0Fsq5ZxUDxg"
    "4va3kRSB6Da/TwY79GyehfrpmBeqDWDGmCu48eSb/M+R+CiUiSm1bPeECZDraFWy9J2IN/eRTbsxsz8afTNW2AZtPaSq5PNo"
    "mpQCFFKp2C9yM1FLvkHPvNroHTzyC+8v9/PHQ8iue95+GKTWhJfmj+e1CfRazVPDCHRT8sqp5Wu45qWRAN3iphSrOMUJi8y/"
    "3XXkZ5DwUIx7V7+VddLHOt/qVuEaBxFoJrlZdMVvPZxntFuWxQTO8A7UlMOhn1IoNopmOHS91jn2EIGZ4oonqoFZ2sxRPzsz"
    "m30Oz9S9EsWgfyaeHIOFmW1YD0xk2VFL+KljCjsOb29kVB1haE5K8F13hjX2knVsE8Y+jQZTSy+MLpHPeiqHa9/edERR9cOc"
    "E2tJh+uPl1SQVQCnu5IgYm8aNxm3jvTl+EkZnW9Fs1d5O07odb5lCaBfYFpjo+QjBg5hmJluG7YYHHtsLEbNwXc3mo02aH32"
    "RnRCponzqD13l07iuwZFLSZ23WAkv+UPuzIWj987rmttiUU9/pFs2P8yVN4ALLqa5T1oP7tk4C8rgeiSIFSmGJzVCy4Ag5Ws"
    "m3ZUFMgDBEuEqFpsh8Ca7PKlnLF46g949l8CaindfMFQ6VZ7nivos7v0OM3I3x2nQMp982LFZs3RGQoNn2cvfs/Blp9U0aor"
    "ll30oGpwSJ/LTBcXeNpJgMVKtzG4yRi+RZ5bQiCGOO1HbjmDpfFfpGRZMXkTtKsxi+Acdr4FIO0i/0x/byl+FbYD37O17Icr"
    "RL6Hr3pGs9DnPvcPphbjXRLj+jH+VyHA+LABTYQ3eOc3zVO2j0LEIlZQ5fLFkAc+N6jgA5iEMxAXSqHJj8dkhjcx/f4Ia6GO"
    "7KfvL7RER8YBiUOLW7gzGEdxb/SNoHxegTa0wbqVZzGfxCjPEbrynb/vl6wWesPym2zY/NS1gRXXtRy2OYzPkY9Hny5Ks+RL"
    "q9X/QZN8hlmxw2+6wpVQbu2PBLiw+Jez+tL75TxuxekooZTXPTRWJhHC7GXB/NPUpCSexNzrlDBOyp6cHkTnwUychHwgwou8"
    "DGESxljMlzAWOnb9AevDIjtlGQiAKm0Ob4L0FoaW9aaPqLbj3rYNKxXm3OrgJmCNRkT+WZ+682eJ/Fs83fBC05Wmrs75ahx0"
    "oOSm+qjUnHlVA8aKN5EOAurHfSnlowWqrUzucmimPoq3S9pkDPw6PiNQrJqT7yTJIV6vSrn0Nim1FzmexNSlkHV0F/rBzv4I"
    "rx+vOSbzUBI+YtgYxVM5siS7TrBKRSm0CsvA3WD5ANKV41pIQIwX04u9892LU+XHLJgMNw8QWlkFnk15nTTx4WJfUhPrk040"
    "kOsCylOLecpUPZ4mEPg6lEeeRhjE3fMhcoK7BZHn6XvPqa7gSFgLZfkQKe+TC821x8VD4yzMchfnhs7uvXnWiF/5Kl6VCYuF"
    "dTSk8FhkLSzgAxfIpshPvYKUnHtl5zUJeVRcEcbXWb6UJUe+ONEgRg18oZoOcRuZgFr1hAG72VLq3Ao3VRXZrvuqx5N30eiG"
    "81dTTrGoDIl3FhfXve2Qr1BQnnlg9u4kiv5BlSalFV3AAplnHQFN8YPG2+CHRaKdjZW0nmOervISs28TqIY2CG9Y6gBk8anA"
    "iysFV4yCo97PnGVXlNp7+2XVLeAXnDjPQ4e3HIVuY2Uz6qW8RCA7kE+kNuKr0rCcjnrLlRm5/OutzZ3V5pRyNnWHAw2j34Zc"
    "rhrq4fvm/DfNM0ZhH9nurIDbZqbjsCKmfTBIxoF+myUOmlcNsiTejygHdPhhVZ///b0r+2IwxyubmQjCzMsS13l7mfuNn5HJ"
    "IVFszy5WzprXD1ja5chKlHMkspvFlrF954bp1N1pm1i3qw6R5RHVk0xyHpXmNfqUHHA+16jXWGP76fJrQRyYG6aAJiG+iYFk"
    "JhIn+XvkPtbcvcbjM9v04jr7pshjHQkXWi8GgJrLA4eRAon1BjriPROXZCMdmrukfvXtubOxhw2RzWEhW8J//Gwn3PFNYiMZ"
    "eM7qKpKG6iWRf/TC64ImCR4clEpBwuyhvEaNkCpnGSvENkzgOULmpp0XGzBcHIpZeXP22EwmB7VuuJRiWHvCLWGMza0iC1ni"
    "MmiXQHL02Q4IUtXWNTD5ZNZoloTABkTZsoeAvhykGQRttLwFSsY/8pQUSQ5UN1/RGwKgez73NqX4LVw6vEXoKbeLH8ERGc3o"
    "FeZQjC7OzSJjhCKVWSAany1Yeh63VPjEypox8N+1gX9nn4A9T5cOYthSSMMkjwLhATJssuieZNFRCW8QI50ldxUUr3FlzfzR"
    "gXQlOwh9L88Fz8VVz8Ck+E951oIAd2ttvp1oqXm+kjnj8orBkbiwFW3pRR0ITM7+DagkCCla19cfdsE0FN7FWhwGYYvX+XuC"
    "CqAnQweoS8ckD8yfqcMNqpJloAp97b7nvXqCvGu+vQJb9tI/Kk+g4LCgPptSkuq9bN5ekk+H8L4ut1/2Eal3mbZxrcHULRen"
    "dT74geOVByJTvkMyDMJOh+DvgsOThGj+IGSeS30CSRixQ7entZfh+xp4inmix3CAGergpOqe41vsnowZjQPycj1Gd4SE+HC1"
    "qeAAdQWiHTyuTz2IdKBVrZBfy4lahkKb8amKwMscD6++rTMdhaGl8Hclb+567ZhoAMQQyRwKfuB/XRDOONBAXJh1lFi8P7Ut"
    "mKe7XcTAKUl8xsHKRJsuTYJvv5nxULXHQGtH2pKhAFANea9qYEDR6JPGdPTP41mdR4GcArrbBI1TZzo3vtbkZ7ACwAAQI5qQ"
    "6EZrZYmw/vs3S9VhvSfWH/y78SGaZt7u5eoT46/p+Y1XRDOgOIX78sMffYJGC16VNUgJEwJGRXmclAK9ssxzZi6JbDFU2vGV"
    "Z/6Po+rAXLZHojpdl+yRPZAd/BrCi1CoaUKZBHQzBu6hq5khCfv6xgWTY88ueYOMUyls2yjc6GYYFv3BnWXLRrs4jqxn5K1J"
    "+mWsudd1JhPwH6VjnYnaiUKP/OtsEAH2QkAwhWKlLJK9gakZPxrAoI2cqZIohAjHE7VM/KWQSgrJB4imaabsyZVKyA9znROv"
    "gT4Xm+iRbgDfLm2OFDd1BWmzw595wPqJHipeHygvwhYil/poP8TvOIHTnKT3yQwGt6jug6PWHW6f8CEmtYXHGIcHtU6HNzvh"
    "m/Lf72brZKjRE31v9aYhMPEN/ODaJ9/Pdkn+T82JUWshMtQpJ8t3gBwqU89gj7QkAwmklRXt8oGR0DGsKlXUGuMwLXB5ycrx"
    "OLUhnt7z07YkK07m8J2/oYTFa2bGN9PYctrsiI+rBU0JQanYoqMPs3VFXgPIEQJgpw/LnEJxmwBNQ8at98m9yMixK3krwdCy"
    "xXL/3Nx5ztiAhL4510zwC2lA3D2yUH7rCE3nmtPcaKmxq5XAdDIbzETUkk6R7jYcT6K5Wi62+f+X3zHh+6p1/uRyFQUJ8QLA"
    "kuH319zmKVgtqGbGJdd3IG3piuTDuKhbwwLa3v1H79g6IC81C/Az748v7wAzfHgjey0AGHJyKFIxp9mhFRszYQMMZqItQRDQ"
    "8QV/WX44ewOB/hQ5sbK+huwTu4mD2N4X7NaUPd1FOarhd/M7uTdywiOhpEt/aOaI4FL3Y7o8mqSXoY0p40mEGYZLl/UWYV3d"
    "TjmChG0KslitzzkKucJIYpfMtjdyXU4/S4c098D1kiDhcqRCDzqfGcijt/d0XAZob3N8xwp0PWd0s52YgtoDeIK9QQqi+xNX"
    "aRqy5d5o1CwhL+XCaEuPv8vE07C8QFRIXp9fR/1Fc0FSoxS1vQaaglb7l3vud6q5dCtkA2nsuzBV3ATXNwxlMeH8jIpZOJkl"
    "FSGbM7YWTiEpawo2kLQ08zsA0MMcWa/Vc8uu7z4nIrzkuNp877XUXgiYGlwgO8JOrKXp2FymAwRMLvMB79gzUisXZ3QHuBn6"
    "5awAAkovChThfJvg9YRY6wuzlKsrqsRY+2FIaIDT94nk4ALuKGHvAv+G+UjJJZHe9AHQxne9K4cjheCPugPL3n20PUPjyqXP"
    "kAxKsvB2GpraN1Mia5uFmBjqa6U3Aqc0OHxETO6+78KHAEdjzlIbQePjhQCf3joGQjJT8dKtYTvGM8QlhV0iJ8jigFAT9TAD"
    "1YBZLBAjIBKZ3481XyWaVQfvbYR9k0j/rU5hIafzAkMe8bZNXZ2ASfLf9rCLrIMQHMUrU4FjF8j4Z0ALH+PuEwJIYT1cOJH8"
    "pU9Z+bKbENBIbwkPMdhujvCYdMEUBlCUKbChHgOuMzBfV819wEQq5NtItzf0P/gfcAJy7rYh1odv3pJozHkScuMQNZitlztq"
    "imaL+byuch/G2dmPnxgtNmWYEnw3K1Kk5aRaWVlUVB18xTjh5O1QgCkLYrTtwASsbGi/1h5DoSrmpfHoopRbNrNVltdQjyb/"
    "blJBPMl9hm7NNscI/T0l493V7gLoRVIYHkXIrxuQI5K57hfGdcROJpvZzv/FfSntUIJ9h4/TDy/+SOAlw7aLVKzGyT95uoGo"
    "O+1ylSRj4OW6kEHDKcsybhzKrRTr9B2/YA5zVhdh9eV8xF/8IdAOwOcbDhJQHGXRP+cYPCWv0i/9y2OJlHyK98s1ff+9bv1i"
    "NfTdlmhWj0614R6zSg8qVeFH8WgeUmNd7TMZGqpvjzE290WwgJ05t51cir2JrqDmkAbUWq+OQx+GBah7Vx/YmkS+wjB4lYPK"
    "Zw5ob1zxqafIpyA1Czgh+BjY7ekReuQkzgZgQmTbgeGDerVp/5hQ9Itf2UgY76gGF7RHZr7oFURPiMFYW1d7Vg9TmlFvxnzG"
    "bhI0Cv1atO52UtbbpXaalEnljQOhApcKEnIuBA5X0pwFMR0lrLAFhtA1kHhagVyX9idgLtI2leUExmqdhxB+0YVdkReooODX"
    "Nz40ZnBJZGtkq44+lk+W5ycRuYfbglzgyDq7UxTIcVQgZBvgP5z7iqVklmOPGtTqWxUAPDHp0j81FI/gEpLbOXD2aMx5pnSD"
    "RYZQ/GwHFqeqjH1OSJYsJAPj08NxHZn3v9vBSkeslAmzmZembN6l0hNSvdMDh1YADQtglSmMKrIJDrA4+ZWuJjPiDgLqWFK7"
    "ndVf8F/KCOaHp9s1oab8UcQV1g0CCT7+beT3WGXxZGn7ZwnCOVcRaaV5yKWcnwSofSIx2cxdntmQLeiGKfMCzJllUMLWZgGQ"
    "HvZYsQspyGJZe6nQ1Mqj1fLPHPvOmkNa1nNW2OJqFHVLjuN2HpOfXbtf9C8z23/JuynvoUqxuTHUYIeClwqkBAVWyG4RnQgA"
    "wJ+r8ICsrGjveGavEWRRjGnnhRPo6MYT74bGMV96pelqFCoK3UWnznmLDs+qI9ckrjii8V39BKWdAlBr+vLBanhTx7+AMxzo"
    "ZYSYNNKDVcjXi+E2Gfi9AIwGHm5Xx5kZPe7Fwtnfz6+HfFhOvFeTE2e3POeF8tUu028mDz3jFEFPGSmZRofYQjT+MmTWAzbS"
    "+V4/XV/NRnAaP7DE8rmHDRnqbh0j03dYBBfnMIU8H2wl8cDfk/Tx2q/rqxTnKw3S1+JW4OmD0TZUlj20mm/4iDuK33xlqfpY"
    "Fz5o0C0Krv+v+IKX18lv6DCKyRElZbJsrMuPtUvLg+0osgc7m9r9nq/qT+HsfEg6I0PjdgSS+hd/hoTqNS+pbBBnoWlh8OTk"
    "ab57vtowW6/i9Lx2redS907C6mH3cNU0K9ED/EYEtoClfy7ztH/1k1FkRdGBLg+QdenQsVTOrjgmTwZbs9dhSosxLmgK4ozB"
    "JcSVEe6tXuyGPxTIKNOiotZU1RYOaKvksjsYvbkNC23O7+1dss4ZDH7X/oSL4OkrjMY5gow92aMRkO+ArepbDwFaFWRfoqIl"
    "qDpAengCcOt7EBykzsvK29Z3DTkdRqlBWIf2Oc8TR8gNVTC1f9+GALAmSXBYyKJMny1ss4Urm7ijnsdXXjrWtJ2vMpUKPlVF"
    "Ixf3VPXJwPA1Xr6f00XndkTY1Bt2HAcH8JR6/O99wOF5u9ztWUSmdJESm3fP0s+zXkX53r0jpyc6hNlZoQRaBkN8uhG5cFX1"
    "7nZzEq1ap6c+kZtSbo6APHFhqtzNsIatfaNXfSixjIrS2JCZWhIZ6TVowvP83SLnu07lB9rFqmTHA5Jwy05pm9xGGco6++8N"
    "EaAIhTMe8RwzmkzsYvg7izM3H+HmLnhSYo97fkuL7bYX/RZS4A0HK4U+JI5wuzzQxqTL2BrFgkOAAt0YyTldePTyxE7mR7cf"
    "NkSGLdR+UTu+LYB2isFUmZYksACD/X80HEpYbZeLdtNOGi1qnKPr8zDFp4x5UibmNq143hS0a2Xt3PUoL9AeLVi4S/5t/Kbw"
    "O0JO7cpWi19pcZvX4B8sKMOYHdhEzGp4Gh+zcyK7IJZSS/iezPWZSeQfJ8baFW7oq+yOvZ1VV/9e5RzRT+Sf53DI/Fw6Yh0c"
    "pyc4/uC7zYoqNhUHgcbDWXBp1OsOb21CoJaDQGJwBUwQf0sgoOEdvVAHPUYLsxFQXZpg+iuGfHUwAEVp6lJtNWURnw3kUeqO"
    "OKviPOS4FSuZBl6EWpF9mvCGxxEdFBG3MNI+rom0i0GBgT6A9mzRTgdd22MQwOr2rIPcSyz+I6ce1qJIxQFrgjMfaHiTZGlg"
    "6x4yOT3ERHzU0TcHmwiEeZ6ZzQuTid2pr7q4WOalwusDlkaKVZJ5KUP7nzfy73EGBo3budKQAH6kR09rfyEYD55omyrcjS83"
    "2EraYFc51xgZyzZRXJlOthiTlvwIbDc6Ipin8kz0MLqqvGCfyWhxgfdZDZ1g5rJIGQ8lde1u/LRO8+ksGIb9VU8XoFnwZ13T"
    "3ufQPoL1QeY3Wlr5j4HD1yQB4pB8w1Ve7GOI7wFa6Muwu1q2sM81eQ8gALwneHXtQEBnXx/mAIjkpS7HhH3mvYW4sfPFSTah"
    "3MFuugxk8tlXXwgH2yY3dzdgnIv4bRLP7ZXS4B2lZf9/KUx4TQDO8H4JF0fr4JW4+K1et7Yg+zQyiRP4X6wySyE/sdZHLZNZ"
    "Bo1JE/HF5Q7j6XNbq+diR4B+wQ/r+cgDueufyGnB+xM1BwNDaVq8rrviMn0LRxYz0ahJ7/7M7JBpo2llRiXHLl3Behu8AHbV"
    "pp3QLsufYpmbJaIRriryy2Ss98V507oE83ajFEj4JYdfQCrVHwljD0F456nsjEskfpyp/K9FehyOlOFCU1HrWyDrirhAHkmw"
    "44WVejuptcmM+ISXy8RgRQiz+kxDquzAvxDCgvIwOR93n3aCxUSwkw2lPH96Va9L3LXcGGjJ/hhPfjFD1H2x+BTkNPalXq/Q"
    "AodLVnkJ9jHn+Dzn7lcfUMeEYMygmX4GGmOXBEWTt9BJOASPD4q4zrkCiyPAHkM1nB63i8roax3y670UyeyFmUDWIOQ08qj1"
    "GsH13M4jZMiHCG54hve1deyjPaizgWkZsahTgKaLulHnlSx3tiDAFs4dCpW8mxeaaeCWTVOacKYuriLwyZjpKizEiL3f0XSj"
    "3VynSck0bPwBe3Gd24ldrmZhznzmGl9L3pj2+zNDDCDJZKyQRp91AtARYzgCZ0CHAN+L8Uh9aGX7okKyqEBsTVlSWpHbwgGR"
    "r0krEBKHN1qK5ar6mubS8DrxNxcRiZP0lfAuTZEgvyM8mcIzX657J8flX1uGx8zzFeLczxHqxejJylgPeXN/deagDVGU2uuC"
    "KnkoHNbi2KKgQSURZP8C9eST8DpmvFt4QTX8AYdLYxhOeHIAtUMynD8YWqxM4GQpR4Fhlz84cqygjcXvJJGQV4IU3QGp9UQs"
    "7byrLDFqCfySR4cY0LPpvC2Bqxg+EYytJXVHZIqJj1/nzvXu9IH82JxqbZc45PF3U63NQfjivjIIE47DJx7teXEpSDv4hPr3"
    "wHTVtkRPrbENNmza0rt1AtAh/SRCGNyuPPArzkcwTN+5K1YT5qG0wGrLXcggE2Q9Li+5ZmXkjC4M0HnjNcKUZ1DYIr8Wjl/H"
    "9ohZ0QJLmB7Jr/94nzkNvFj2yOrk9JfB1L2vCVrfCLuYbqNTlxq1x+mSmdjzIO7uU42RHE2N4d9ZZdJDbdLEITjaqQ2Gg04Q"
    "dLX/ZIIElC9OTq8af7YLzg9QwVKsLiO+w+szAlBIYfkocM2r2B8gcOlIELgqhnA+BrCWMPZ7JEzriCeaaray5/SlQNJ407bj"
    "TPzbHZ6yX//s86OztWDioSD/e01Bwgu4ZMur2D0Gxy4mz3+VdGDxogPN/3ejnqUeZ6C+I+/VU6Sxc+6oqu9EX1hvXRF3jWjo"
    "g3V3SKA/rLUVUFTwIAvCrPXfaBOLIBg1bTEZwUxBIdGwZLBdF4EKKsnUdf0pTb2bVycJjlhGm0Lj45Dh4WVgFeFsHfF6YjzB"
    "dWTnJSDrf3KmAMJ2JKULhf0EmFm5k5cH5EmC7npvL+d8D67qlZC01xmi8A1sakHiXVREWWVXDCHasg2iKJfbMevGdJNSWq4l"
    "zXZsyvlwRzmqqGrn++uHwraJmBVgzCoiQFlW1XxYd7bJAzfLAxNiLUZhiwghdfedsFZuCe4e/YTETCm2EseBMOzL3Vn2/MMJ"
    "pRFOl3zWnWWFCy40fVF62qxyJ6w4ks1+Sy7OclcsaVgNnGLUdNNvwwavtO+SS13MezMWvgjHu+RnB9IqkHYPO766lpRKHKrU"
    "jWK/zy2Ks9xOTf861wMI+F+5a9yRj0IETI7OfSX6Ab5K9nNgl9M78YUjuHW9WeA6hb0S+nPDwrXa1JUInFCH/t54gYIIlDLc"
    "C9KLZYnvPKXbB0GSQyEydT2Zb9/wX8H16yz+qzURyTEPXxyJot10rs4dkDEbSUanITcBxALadf16E0pCXk3GBOILKJphFg2G"
    "D+HRnxyb3fafxf+HeBKYzwzDsHK7QP5hOjm+wNcAdBM21elg5qxIOocfz5+pDraay90SK6iVwaNk0o6hG/hlHK19TgJMwewB"
    "svXk8mL2G9GLj41uOfnKu194T0qMDHREPCTSQnGc1ThJjJAjrAb7ZZ61zKUoBjyqYcJ8uvQCooK6C6cAM80EA7Rju+XuoaFZ"
    "gKlIH3pQPOSl3gwrq4bDhABgjFMgtU13P7sU+vUXm6PfydAUv2E7Hq9/oZDdLRuRHcqNjB6PkxLGEAuj0uwNBmt5BWsaZcLT"
    "gXtUiqHzGb8husLYNVrtxfD3LI0DWjwqClzQM27Wsh/vXnDAFujpYjGz9+adlkTDcU61RGKVqcpvoXn8LPNf6zvsgtnrO9NL"
    "JCMljOwx1xaHQjf6aEQBkmvGw9JGSyzRK1uuKyI8Rwm7E1V270WJxV47oOswCr948ZsIygR6NsjkSGW9fDnv+gy6SZgXe499"
    "c3GTJ3ewhAn5Km4IFN5T12/RGMDjKy2CCFYuZkTVgUzJHgpPQt2TfLjn847XhmmlJWqlZ7WeUcTzApMdhnBUszkannKR98ek"
    "OHSkh/nGMoS4JgqGspD7LY2Iok6HMqn+4i6XctXx/OGr30NY305cImWGOsUjPNUOLdHAB6O8DcHTg7AWfo//vi6v/T2Db3yK"
    "Rhev+cfF2HljpnnP3THaLFCl7KUEBtbAZsWHU7vm+Z8rWjbHV9jXAPlaj623SXDKCxKE7nRH0HwQxy0la8QFy5TYCnqseC7D"
    "GdsUGJKhlvMBMR5nuKg9QqXyJdLqGFi9Zw4k/PUojvK3SzncVW4MfvBiPXQOduQkWjntqBKqSlyyxEe3fUaSZMAvlQqkDBOR"
    "mH558yFlX7Ix4zsuiZ7SMw47WuMUAhVTrgvGCCvV7x86e3cAmhu/65NrAOz1yyvxYVSXZsg2I+7lc3kfhjzlReRlEA8P7XP1"
    "NnfwnPMjP0Hh8x+7CLYCTkRRSYhFs+tohvvAoFSaTUQ7eGlCkiVcgypS+Z1cTUAJpxgKp0yEw+ZDB/4/lAj09ZYDFbdJWXkV"
    "7jYUnd5dO5iQpeaH7B+Adk7JpfrsoTnNQi1F/5t8GEyU/5Z0DBTg5UdgpLC6y2P3QdETp/7OfgFquFEZEHRFiNpC0AWAARMK"
    "kNMI4+bsxdTlpOgB8ZeJE7DADPWxbcSDnDnpBc/rdfakq043+EhaI8FdvtLvQDj9fpmwRXigmmhprNJy2emKCi86QZX8oa2q"
    "P9d2BX1U4EoFYnBV5SBb1H/BltRtGeR3wCBiPVDm/SJsDmmOjqhPXzYehhg7nyGkFJ73ZC3zOMoBcKILRA0aatiotfcmYrIS"
    "2eXlnoQCR8V7IpeM9WjwX0S5XeGYqNRnGvaKWdxxAJ7XmySddZhg1LVv0LQVO3VW1mW6cuWPxqHlRk5M3uKzeyabVdOtryqo"
    "rduut2Py07Xa7FKtTRjIHre4ILEFRNrnSd1bZjAu/ajLI18PvGuJdRwDUnjJkfrlj9tCnMHa7jsBLkXt0KdKkf9pLv9Xv0/x"
    "6jZq9Pp6N3mMBAxo9zBFLIsjzNUbbXSgcCo5l3DELA5Z3S5p+lWN1fQSK8M6n3YB8OsNkBwr0St6cYg1r7utsFivz6xgSOoq"
    "nHN16vT1NPNpgm5cjihr8ARxZYikJANu6qfimLhiptRmUUHhxcPWPreFwQiOjGKdXgti1I/mtTzXHWCqMfiC0dgBG3BHNGuf"
    "58QvWvgt/PRxU/pRnI5XzWpwd6wAvUNeiv4731VlqD/5TO0CwOl1cyhuDdYKo5h4T74vT+UM66vGcEkkDbbXpv4sbxQBQLjh"
    "LQHpIELcumRYIxdUFMLDRrmeIyE3xeZFXMkK9TinDVN7uTgmQC/YKbM9WgVXKpJXWSGXkGj7qrdHHsCivyg1rHBtcLwSRdlW"
    "f8VirC/ZrmDVYaViDwIrvAV/R0a0vFAcrVyamEja1NrGtiqAadngk3Yj0NpX/AdwiLF8oQcx4ZlvZAncfLllbhNbM+/J6UOv"
    "OlmwQsDn1TCamhQxmGfltUuXq007V9zkR72ST11PK/0JXrpMs5rkBRB7+u5QHkzoXrALDINMwfF4TVHxtmgPgkMBYT0+uT6K"
    "iIF998R4wxFgkYq7H5ovwFJwcVpFalaBB+rZ9RyR+ekZ3HWBSWkA/dPBbOzuCHSs0cNCuetgrXG2TS/grLkJMxJRmPKFHhFV"
    "j93A6b5LqddO5fg1CKkC8RXlwRJw6hblJLQ7y3rrLsvXsiyXo83deJcTYOXmZTp5tQ6j4IqZKlSd+KyozVL/EK+vJBzdYrHh"
    "qLSQKJQ+pKmBxEr3LHGj3iwkD2hhb3AzW0BNdkUo943cu9NW19FybSWIHOrepf82CuOZ/WHe8A5KWEOuUWaWGK2YxrJSonMi"
    "C7VXevknuY6AYsLOiZZRsFqjNWXBUE2OCvAWAAWPL4HGa+837echq6WFzJ08Dwbo89KqqPnwCknWT/cr082VEeT8u1cvuQHE"
    "7NWiLgFjwPGwz8tGMOpMKP5KL9G+blSJ44j5eb21S/SWZI+p9jcRmPhh1PWa4JvYEHOi9PGorPlf2eFCulEF5ldCMtzAPlfk"
    "ogDuYGQbjPhz5/7dFRZgnmK59JWDEjo9cBik7I8XFbiU1fEQXIx+4v2MB5d3jRjGwsRkkiqEAEONG6kaUeLTmD2y1j6Fzd52"
    "NqDmURnCrjXT+Ah61v57qsYJu/M+28hxIh369Xy6b46leq5MkuoGcFD+VuGvrAJV+P/VRkTCcSCFdLXe6Z28gfUI4cOVRVdE"
    "QTYfZhzdPH1aODDBE+YVGod6H2L6LCwBYiUd2XuO5bAQib/MKXWAm6Wys6xUJkbDcgYrre6lNlHsVPYwsLmJaNaA0fAymbMR"
    "4OfywIzsS19eo1JcYdfJL6iqwphWsLrh7FUCZiqprDtWmisZs/c3G1WvZKthZ1vlJKxffPh3U3dBFEl6NSmT3ld08t+3VxVr"
    "XJSPOyDGsdfSF+3jWhKQjH4k/eJ69rYT27WYQPl0qgqkAHbnNFNOq15zand2dmvh60mJBnEvIsYGKMVFR51BBNVWH6xf0/I9"
    "FW70vWEd+K3SQsp3OOsKhUYSbVnDUJfMdlgdkCbaqqEqY+7PnWiODSgyaAoz3CREnoSqvBr4gTxemKqepLFk5SydYMFYX44l"
    "2VX8KQt+B/RbZEtV6S3w3YumzrjmcPaJ8bEbvscP/FJoJ/VR01ZmgV6OoT1u16yesbRhGDX2kozTpcl6dOili/yat2aILGjM"
    "9nB8AE9bG0XKrjhR/WZW6EE9ikSHoGZKowZQrZQqCqFdyOZLS4pDOMAL55kxtaqIXLYb8YLQ5hInp+vrEBRCdwyT7T0AJJYq"
    "YB0yLryjmy+PTS+wtMUu6tbiXsMJuAAjKMotfGvLdcIBb/IoIbWoxvxRoO/Qr0QNOL8KyUFQobSkmbyHUXNoanaKH1rAvp9p"
    "ApiIla/dXj43qBd2kE08bXGeTy+HCoGTSgzHjxhGzQk9Ejpa6ff0oGnrYTLLsNlJMS5fVK+0peCsIGydbtur4dlscCt+BFoX"
    "6CBIZ8KGxXPHxNz8tw5NnjS/q4/MiaQr8J/lR6kKusN4b8zMV59aumrYbVO+JulKarksxHyGHmHya+EVQZZwBI7CkeiWgxK+"
    "Y21VH3yD4Q26L7ybIr//U58fif5JQZTgf+XZcn0ge7XFO8NIXxQDbZg8xwXNAplzycuV7RLl3F+rmownqvoNkEv5Zg80PTOz"
    "Nq49B8AKeY9jUqxP7DOUiByRHvCCsFLH0QdPVIE2Ze+XtnwUGDAS/nsajh0u6Pjh8NzmSnAiq5vG6qN29Au2/2Ge7C7VB3+g"
    "PvJuLkPohkhKg4V/ixr14M+fZpviOCFWw+P4iGDnf0G98uW7eX1GYTQepsBNDci+oHwacH6i/WWvjDPzjjr5+KXnjme8Lg5f"
    "udC4NtnI+EesW5+p8t9a9uab66Du+UedgBBglVghbDwuk0JvxZzmKgjRpL3swI2tFRtOyYjHs4nWpJryTbPqhlUPUtFdcJZN"
    "Ei2MxO3rWh84dbZR4p2Ki7idl6UxhSoXBjLGR/T3gbfU3VYglZMMyLSMznD6olxL9SCl+30gQK79tpyC+psZX834m1l2q4+V"
    "dt8VtHEj0jTCLzywzgLWsWWPprIcpE8qC5n7FQUYOViJf7+Q9hS8ew7taV8CpTcP68hZwAid3BiTclzSjAKVVbY0rqCGrcay"
    "0K40/njFW9AqEc+z+Go0EEsXClemYn0Oy0prEgKPgaQKQZ57lCeEgaDW3R4u3hBKQHhIu6YnvUCPTUehAMQvAFw1FZQd0GGx"
    "jDVly3gZyHiPlPjgQkfTnffOxXxCgb649WlBwrv52CH5d4VaCLhpy1vGuuIKJK2LZdXqbpL6vUq+XTTU5rKHyZUtYwdDsaNc"
    "C09WKZEE+sx8rq41EG/NtSj/zZKi9Q8tRfmKQmA9hgUqxMbuXUNT+9+svjPoZXGttQNuL/XDsDh4Cm2lrjgacDIvwhhRDNt6"
    "UUWwQncSy9x22UIb3JU/gB3izfzQEscin7xVt9iSVC4rKKBmEGp3sfDSD2cjA/x3W5bXW6uUnsOgIoL4WPthTnP17kCrEd/K"
    "54KHpOM8pSN8G6oia9CWZOd9gwdWKv5FnncTK+7yY6nKdp6T7avtRKvHHcexqZPlwSJrsBEpzQW/zwgD2ENZe1AsTheV/9Kd"
    "ksZVVXhx2vVG01uUUepqJtOFY8125msM+aNRFB1Mfig+bhvCY8U08mWqMIVSutxaEZt+SQuBePc4aIHPHO8SmTrcQ7XbA6eH"
    "xwfNohkzR916xajnYayLHB9Ddc7RCtyFi387kOBKGYErORwmSQ8gsb/cEejfsmRwEeG7Btgea2R926CvkViEpWqpcvsMsj77"
    "xH2zUj88Ietv7lY3YITMJVPxT7RYYA4SojDVKgCjg68/xNDiGmwYxJRyxR2itKitFnn6GPu9/INI6WA5RLXptGbyV70JUZKf"
    "mF6tdFCRTBrc68Smdd99JG3GmzC3b3nXbhgAc+LbW4LcDISBTFT4FXInTUrVSMW0PBFDUxYs5yJ1AixT8pVlAVWRV/jXdi+b"
    "bS/uBjTA74L3aAnOhbWCRGw4CHVkXkdS0jtwHumdcpau1CW0zStj8/whK2fJ8YKlsD33aNCsCsB7rN0AQQJBi+9g4kF5c4pN"
    "Vc6WNwQ+nG2vjF68r+shdi1U6ne7I/eaR7PBjB2D8qyhdEJbg3B2jQly0QiXREfhlz6JtCnLoqvb5dAjPpkM1GxBlVn1mdJF"
    "gFu+Bph/xuYwYtvu43v5Uigee3VcUM3EZmD8oA30O25tKLWOcd99/Sg3UHigTRvTV09Q+i3KeOS3vBnyt7gZj66RI1Pg2nP7"
    "sIlo1zEuLzz6IQhd1nVpaa1aihZcfMnZuXqu+13oSiprNgYdbW0wK/amNG+8/31hD5DKgbEcD81LpQk/6nb1OOGdYD5tjLLn"
    "8KCqtS4sacB3/rPoDOBu0wiQJC0VBqvZhN+DTqSZVmUDvOEv/56JLBKanC++K/AkMbT0HlHWqd2XOKJa1qZ5gEfhRnLbWRi7"
    "y/uxIOFMjnMmhnTGYigm0L5ur2dX0c+GKAL1zYU1+crNI5dUzv8Bd3wt5tZVQM5xZBygAW68Fibph3N2d+YIHOnx2qOt2KAw"
    "YTvkgNLp4YmdCOFJW5fA31C2fbPvs3HingsGnKDvKnX+2c7X6Xj7cjhMXPys3LIYv2+hzF8hadcfTIrfzebaLe+NzRsjqbfh"
    "HHX2duxdyxgp5hd7Vkku5dFO6GzHC4vJH/uNB7Q1qh6v4taDWxEepHTQH0y4hIgkBGUEYOHGA+Q5XnbsegcqohQJH20zhQzX"
    "8guB9pYt7mtzFGNgFDkMsiHZ6Z+JW/xo5Yg7eotqpJXHT6rXDAuK8GHajGeab0gAEmqPby9lraD5alV2YqEPJEHv/ksW1Kuk"
    "Gc99oBbLTI/dEc6SFZmUhA126oGPulPCqTHguHQaIef0kfz8e0EB+mwhiV4Nbnm7lXMu4lVdtuB2vTzG5UqFZnNxWp2iNHmF"
    "yuijhwejD22lCh88wbeFWeuqCPXp8Z9FVgZdUFjdMoUpF0pRj3FECZz+kcXcBUM0i5P8468hy0NruJE6uKXEkaHRmIi/ap8/"
    "PohmsNIlHoVhyhYMk1HJjG+bDfXOngMpPZARWUph4H6SWBzgAVTzLBOEFs/X8uOsNurWfCO5/Rz1fmrAZYHYlOo/qAB432wE"
    "w1/8y+LiRNQHjXALO2MUKR5UyRtljkAIrhcYLyG1gMxfcVDDuKHHSBRWJwX460seFlV3vHCud5nvPhkFdKve5Kko2Zs4J55m"
    "40MpzeHuq/kNPPiH0Pyki7lgm24yIQiJxkuA/dSNZ0BhQuOAhwheY9rUMmZOXoPp6KP6nQQC05+cPvOJO9ESI3wAJegxzQj0"
    "oER7ZoWheiV5HvOpxV2L31UkOgA11ExQ50b+VPZme9JcqtVfv6EgsRWqniVNwf1hBtmV1mc+EoFwTBnmMYaYDS4FDWLG1Pyo"
    "pBkix3KD1IVlqkRK7BsMbZ+jZWYoLJRjiONcZPXcz7xO4JpnG9ofi9tez8oXtmsTEzMRpTD/f2ZkoNHHr8tSOWDZebcUU1Z+"
    "kC++VxLdbmWTDVovfmca8PJN+KyGlp5VqvRhjpx7V3f8yGTGwbGdYav8qvkuFUCm1DBy/HJ8qNCUWA46RfSYoAAzgKMbe0kD"
    "oz06DQnY5PwlEE861Y601JPSGszpUOOVUSWzqw20/Yo8aiKanqvOz0VUZboTJEJ3V0Y7qIWa2bSA53iS5DNPJR/5fmw7nZMj"
    "jBY4YpBjhtix2JofL99AgNjmP6wQC38PlhkqwXqxyUhX7c2N55p5c7Pwb9S7iNMT1EAoBDoWj6JyGe2vBTRmGUEQGGp6bi49"
    "11QWsq/Qjdb7C8SOO/ickbsAEZCx66ETLtq6zA8ylUuqYxkTbFEZDKsKGr1ks4Qvu4hj9kWkkWD6MmIhwjAeNH7WucroidVR"
    "4XXo611/1u1Q9axjhGwN7CQLOzQZztTsP+WH7M5/VpLVU1ZQqSu9VUAFseJOD182NcSM/NfllBBWnOtCEBD307dh6IISw+tB"
    "nlGVJFEmh+j+bE0p1aMa/qRH9oKXPfEGS+qcO7fg92tEE3/UEN9dfxggRTKwk9p5M8O/CCkHOffcsAfbhTy8GDDNVeF8hxdf"
    "/s+QSBh0jzMKNGRgxdjUJ1PFpln1sxvhXRc+ttxxebl2r+HE1H44a2isbmPs+55VNz8U1Eojg9h+BYbhz4aavBR+YrzP9w0U"
    "XQEPS8exv1BOYJgNceoQaESK4oV0mYMrlu8CFANqxi0TKGPPONtpUKyGWFfN07X6LhbggHSb8daE3JFoh40VLdhhGDAm581I"
    "OJXJJafX8sVzEer85GAt5HhAPPGpOB7DpI72F9ufMS5Xgpjtdp7Ex2QdXxtLRrudIAm0NRXIXOeXMfFrEHX5CR5VC5Dp6ghr"
    "7ZNkhb+XnBvueIC2aEbt/Jk34tTSq2/Kw8PmTcJx8o9Sb2zzCYFpMSZNj5ejQfNAUX2gdUlZuqUCJNgWkiBnAYdW7PhKgJhQ"
    "AYpqEX116O+MYXzj4/N42GI90+gh8SBroz4f6aDh/hLyjK3ZiMWQgtsIutISMgFaPC/T6mIvg6rpfmPdXbLWNmo5sVPm3Gr1"
    "FZp7JvJBrAwp+cPzq2o+B1qi22As6zDEWD6oyTwDsv8rSrHAzIExf+lPq+VKvgXQXXzWYtThuQtlTwjb+PyG2/ds3wbU0Ayk"
    "qq7CN/CjV6rDkCPacxN2EECNKUeg3Dxin3Jw4OHGgCQHoh/PyGBvAFQY83vDuackwq1gfJm/lq0bLGm/u85qLmkGFVa8yn6A"
    "B6FQ2elA2eCybyyJzDGZeJ4lVod9NVhVyMAXDG7OrcFkZwFp7TnFo1Aal9SHPCvSbQFR4C+l/0QVaj0BLdyC1paGkDXV0ztm"
    "j2X8/OISJs2lwAMAzkpSJuW0wlw76Xru+JEk4YNMKhSjp3neGW+gxKI7y/PKc2wIqSk35RCq0YEcRNb2+Of1rpTc/bSlHhVb"
    "S8qH01QySR4FXHWoGwW37imqzNX7YbH6uChHcfahB0xSmbf2wsB03cOQvyUjKOoTsAGjrVH1qUGmIaYnNxQ8rJn5muYYDpbJ"
    "NyZ8Xskk4LwwftvriBInG8PwyeRb3tNSXN6VEQDdF88GPqXm21Zs2rWQzYMRnTPbGjxm83jePPpKuWyThng3VvBZQRXhz+jG"
    "l216M5u3NPhf5ICxz4Y08BgYbH7bqbgblvVkk/b0c56USybfouR12uomuZDkKPycf9R6LxdWQyJZSa/ZzQ8j7Zy7bqd78yX6"
    "VeOuLgXErGdKq8SIF08xVpvuzCItSkE5DwgZ2rmK1vL+TcjSsAAfls0ChPyjfdr5rry4vzW50P4E0KWHb29St1KcgVrZpg3D"
    "LjVaFgAa3gyr3Ci4VCWmVHzDU8CRv02YFeL3JgpX3HKaNNBClGkqmYjiQo2DEfOSP6jaE4r5yDmshTroQVO1o7n27v6QlcKn"
    "ftO3ULF5TFnnUlMG5oqTEMFAYhgmcMeRwlIoxTglPk9ocFquLeRPO2QtZweG3igTGb4iiqWz7i75lScsUlEV+LISSSQg2fgR"
    "Cj9PaCUQ+vnnNUYnhs/10j86l2Bv+LGuAnQGS8L14fL+he1VVJdkyAxDQQhNQn3oPzvQZ4mEnxNHQl99OYgMZkseBnFJ6EK6"
    "Df44ww5vGXoFh8g5SJeObAQvpV5tyyqKjDJqecA7skBTlaKb24knD2RaJkK+FsW+yAu/tIuGWNTlt5SzcJr4GeiZye4LcOFR"
    "sDJyX4NjMkbDfuT1zAWovVAstdUMs5JAkTdZByiLBQNtAexgs/ey+yHxznu6PCavCwAGe4YQFM5apb0q5S58EgRzuwsBp6Pt"
    "pMAGTRuYqs1TjmI4l5ScF2y7gxrP3exvLXALJ5D7NbvhlXKWW0KZxzYGIOhpOVT3e/M78ALidM7yLcx6eOQjGnT/oqrDyDZh"
    "ciz/8FM5oCaEeFY7TfUn64GWDe9p65s5GcOAcN7+kAa78ROEjf2xV4gKkTautUYEkBKFo/p8V1CTlpbAdA9ozv3al7UTstvy"
    "wmj0WRze3DraZxm9Z4xfhTs2Fn09oqb9wFsWiFCibljcwQMTvV2nfUede2q/ufxZDiAqScKL6ExRlO0oDjH/kRFRHrdLdJB9"
    "wQzHn1e0TPc6lZnNOalugGrNJ2yiLv8tUSJwcs0bOPqYORZ4PL6ayfTApBCRbgmX84g6TBmYQQcPOgT0LPKsKThDfIr97Vy/"
    "c6kSE+p+ONTwMT47WO8of51IkITglpAm5K8TOn0RvTTjgKfLLcCTvvNddx9Cqw0lxOp/3YS/xqulHMbKEgTMeDkn3pkcM+Kc"
    "yblcJCJviHfPLQXZcCx9+cd14pQeOgVn8dvPAyq19BTWzTcXvID6jcLPJto93E8Sla1J53Hm1K/O3jCN2YP0M/Vi63hAp1df"
    "P/HLO1OB0zuHJIdeMt3LXvZprTLT3Suxl9I65ncCoIdpqTv7lQXaeo2+DUwzHqVwHRfj7G1mZBViIqwlXz7xAsolud12Gtmm"
    "AMSgKA4IIyYi7FToNyWpgIURGvrwGcJCz9qez8IyLQ41ZUkv98DH+75ImKKdCHa0/SX20xwOXXwe1pRwuA/vYQIItS1C92fm"
    "UJ/NYNtnpW6rejA1ON3MwhOV2GCuNb5QtRqvCbIyrQBaN5gnMwW5AXRmGucri/l9o8AvS2WV9734Fej4C8fkEg6FDYObAoKj"
    "ufndfiRbv8DAOa+j04y+2oNiHusAtHDU+T7LJD9JEU9oEiaRLY1cbmYyMbCcWaKovrv9KUVvjJi71BPhbN6LlHGRXcTqXB9l"
    "zA+V3ySL6rS+KcMVbtAHFsr5xgbHgno5wxlUReT1TK9qR5XoPy+sWLFE3vbXbqV2Tuxjlo5bH7PYy5lZAuYpxrI1ijyphzy+"
    "+yY3hR8HxzADvNk8pP3tbP2nQcIZK+tCmbm3H8d6RLUHDGTJBCAUyk5gGXmG3UrndT8IYiajexID7ZWB60DcvGLRiTGIC6Oa"
    "UqjlAKQtiIbVFI49KGyTtVQ3G8d2qaessp5diS8Ba1GDfgRQ1j3kesh5oyeE2T/8s2+pGmQ4MAm+I29S0hynQNjhK54JbKiK"
    "AZYT939wGFsqG9qwMqS6JV2pQSZ2sEZHQG14NiZHsmjr7PIOiM1wZHXQDz0+T6uNpXjVP91T+58Sd4Ie0f+1He7k18Ele6pk"
    "NwqyW61U+VZHy5fVTv5kaK76j59Ctn0zfctbMM3yaFaGFFM6+5xh9Zz2rR4njTFG3omT3mSJMlhQLflIx0j08bbiST3idhE+"
    "lSfqCjOZewkt6Xwwz6smbkAGiThIVEQWn7plREE5L+4Uz+sQoDWaaouTw0BD0AeoXWEqSfW90nHMs5dMV27o1YbHchPBWEgv"
    "luj1HopbBnsguKPmQTS18mlZ1BlcLD6nc2FHceYSxWlK9Af/cNxvZrL6JhKlzSeIY+Sovq4R3MBL9dP81ZurzDZ6U1j/D8Xh"
    "KPnJo03nHm6wmMNL2ROJ+ZHWlMW5FCpJMXyUxQkMx9pn2gOaUfaYLh7qR8UPj0mMoHcPbbW9qjE1Di/rUDKdF45uBif7XEnY"
    "NauWM5JJbTumbNwyku2NSCmzx0O0eovlawpkpUGP+OJayt3Cy+hSZNxU490jGvi2K0YJT4oXdiW1c8jxyHwj6SThemP0Om6S"
    "+g4MFkTdK3bt+cM7Jb4YJ+XRYlRSYqVSuHVhvDVN5ZCcJUUsITaPZbOhzSsQmTyqWxirW0+/gpln7Cpacr2J05WGkjhtYoDc"
    "32hlAQi7mKZ4+M8CvNukoK/hz/AgQFvy79YHiwxV0R1lX2j0oG4+/eU2xRxTV9rlPXngJoln0YxS0Xg2MOjKhzAQOyeARQb8"
    "pBf54HnW/0yi1zjzBjlhDSdm5FmoK3nO/Bl16hUeQTYapMHou24FD5ZdPvrIZC/U/OEF/9GTCIGg87CCmqFwhDhV3m148AmI"
    "HlKVBom/YDv98VWScJUKhN6c5iSG99I9NrllnM93pm4v0OEsXPOVb1SIctP2E/o8HFPmemIJkJiut347k3UgI8Id00CZH3oF"
    "Bty/7ZtkliI/cilzWNByXIKSdQsftNWNF4uEzXG7zrPYW5SGNR4aDG7Hl/dQ0S7ZU3yUTDREJHUcRSriwFEkbFsCHyqtny2I"
    "NsUwAz8otRgtjsGDmLyoRRyoZEms2MOv7EwnvIjhock2eITIxda01mkazNHMmIFTLZ9SPPpfVyDrDq0P6L9KdR++c8WTF105"
    "zDJU+dOvXvdVT+QTTVGvKiTGEFb43JJv86I+dM3/G7MmJcLUaAWpOm1t4Eg7gNgghujyiT5RINmCe+wv1qqULljKX7X7g/K4"
    "l8aXpLUkvC7eLk1RsPJYiz6m1XtX3WbGArbAC73VV29stWdb5t0KIQlvp6eexDLWpw34qC/ulU1gA3rGC5Mf7X7+K/P86bi6"
    "Av/5hvIUGl+v9MJxqgZsc0CZMxGCOv0m44pkNn+NtZuqy5jiitv5at1seQeOeaLxcUadjEYFxPaIo7ipZuK1hyq8EiFPVU2F"
    "8PdfUlZQRaFNcs8gVDaqx4SYyfQcK7l7DtbOVhCTO/qmTRB2VtVtcqQr3coTEB5bAeDxUhfBiSA+EkGEtphVCD3ufLHZcRVp"
    "FiAIV38zQIW+mz6RMwx92uE2cweS6Uw1QmeIZiDRP2HLdASj2obk9lCZgdhgxunzo7NdGYpWI7WsEyzcmfgeD7MU2hWK17o/"
    "5OWztmAe9Xr6YzfaRQBm/qFCNhUj0amJwrne+T/b8zZLbiKEa9/ExB01348n0ZGgEb6pHebxTWK95AM0eOox3P3sQwvhweKT"
    "eOC6EBaJSkVCxACCi4q0thCeokG8CvVvntc2Q8OvFHmBef0S85RxcSqEO9mhADu99rmvlj+gRKilARkwiXA67s5xLttPtNFW"
    "+eGv4j61NsuOTKKlwerOTWmjjVcT51E7DxnOBx6PRli7uC2mo0UzaDZmtbkyXjyKMyYTKIKEnmoITyhrp0n+1P4XM2BLt141"
    "IM+iu61w/tdy96MsalyOX52ndQqLbFitkhdgQ3LdjkCuCAx1QEcqVqaa3DDADBkDbqd5kq63QdZt/Yvtnu2clZ3viwcJZLbx"
    "moJOizxDEwy0v3fM2YXE6+3J2zsUl9lHS4/+9YMuzsTFgcmt5EqP36fDGn6Jtsh48tNhX3VWq7REipOHur/DhRKAmoNGv+Ja"
    "1Ls4Wg4890Z0dTIZGW3e0HJHbU9SDLQ4PzIhEQwjta69tdn4KBZNYhdiV3UgwMiPGC6nU3xHEqRoeKTxit5KD/lZeJz+m/fg"
    "A9+xzsl+ZvbGt/kDP6bc48naA2DCQRJEl6FFgpmID9Rqk4g81eQMhy1wQpryCyiYq7m6NYjw+8Y4eVx/pbbdqPtTvivUdogM"
    "16mC7W+FSt37NGn87UT+7ngMpYknvcEemY+krqEIBbzMnX1vePQa2Nruyh2nPEpETo79xVblM4d7MlPHGAYB3lahux+MqaZn"
    "7R6T5XgpoyqHx5AFQBCecOQFYu+rOVyCOgZkoFRBiprFM8oAwVlrWCsIyQr78WYH6RIwI1pmQZL11uhhNN5JWUzykNwPtX7R"
    "K9gxzZt5piInQlVvxn4RA+CgGUAfOmI0pcdFbit8gwQ9uHASuu2cSLJeSD5t+NZ6jwAAADzxSN/P4jBoAAGmrwH+7wbAXQTJ"
    "scRn+wIAAAAABFla"
)

if __name__ == "__main__":
    replay()
