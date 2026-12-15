"""Check the list bounds after accounting for already prescribed evaluations.

See pinned-incidence.md. The same rank formulas are used before and after
this improvement. The previous charge fails on every profile tested here.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from functools import lru_cache

if __package__:
    from .frobenius_jet import BLS, hilbert_slices, verify
else:
    from frobenius_jet import BLS, hilbert_slices, verify

# denominator, m, W, v, h, b, A, strict cutoff, rank, source, cap, extra bound
PROFILES = (
    (2, 94500, 56388, 126832, 135, 45, 725698599, 68553025855732,
     12133406412919785199975, 13028145933141844194874459811864, 15338, 134542),
    (2, 94500, 56388, 126832, 132, 45, 725692596, 68553025855732,
     12133406412919785199975, 13028145933141844194874459811864, 15338, 134542),
    (4, 78940, 64391, 140584, 124, 43, 478900261, 37778288956918,
     10964304352765010305647, 11772832154629257452254609550224, 16652, 155826),
    (4, 78940, 64391, 140584, 121, 43, 478892251, 37778288956918,
     10964304352765010305647, 11772832154629257452254609550224, 16652, 155826),
    (8, 68000, 68898, 160104, 110, 49, 316316121, 21489465352244,
     8624875652614985811393, 9260889715012158388876482755909, 17142, 162599),
    (8, 68000, 68898, 160104, 107, 49, 316308074, 21489465352244,
     8624875652614985811393, 9260889715012158388876482755909, 17142, 162599),
    (16, 60100, 73388, 187864, 98, 60, 210009051, 12607539731264,
     7362291698009553548756, 7905200516641522851338295594597, 17496, 171728),
    (16, 60100, 73388, 187672, 95, 60, 210002044, 12607547968101,
     7362291698009553548756, 7905200516641524558687744463779, 17496, 171728),
)


if __name__ == '__main__':
    counts = lru_cache(maxsize=1)(hilbert_slices.counts)
    for i, row in enumerate(PROFILES):
        verify(row, BLS if i % 2 == 0 else 2**127, counts, pinned=True)
