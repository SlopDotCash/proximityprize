import re, sys
paths = sys.argv[1:]
pat_mca = re.compile(r'MCA|bad scalar|bad label|bad-scalar', re.I)
pat_exact = re.compile(r'first (bad|fail|failing|failure)|exact|last safe|first MCA', re.I)
seen = set()
for p in paths:
    txt = open(p, encoding='utf-8', errors='replace').read()
    # split into sentences roughly
    parts = re.split(r'(?<=[.!?|])\s+', txt)
    for s in parts:
        if pat_mca.search(s) and pat_exact.search(s) and re.search(r'\d', s):
            s2 = ' '.join(s.split())
            if len(s2) > 700: s2 = s2[:700] + '...'
            if s2 not in seen:
                seen.add(s2)
                print(p.split('/')[-1], '::', s2)
