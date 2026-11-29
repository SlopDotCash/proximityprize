#!/usr/bin/env python3
"""Debug helper: copy a Lean file, turning every theorem/lemma whose declaration line is
outside [lo, hi] into an `axiom` with the same statement (no proof, no warning), so that a
Lean run only reports errors for declarations inside [lo, hi].  DEBUG ONLY: output goes to a
scratch file outside the worktree and is never landed."""
import re, sys

src, dst, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
lines = open(src).read().split('\n')
TOP = re.compile(r'^(theorem|lemma|private theorem|private lemma|protected theorem|protected lemma|'
                 r'def|private def|noncomputable def|private noncomputable def|noncomputable|abbrev|'
                 r'instance|structure|class|end|section|namespace|open|variable|set_option|#print|'
                 r'/--|/-!|@\[|example|omit|include|private|attribute|universe|local|scoped|$)')
DECL = re.compile(r'^(private |protected )?(theorem|lemma) ')
out = []
i = 0
n = len(lines)
while i < n:
    ln = lines[i]
    m = DECL.match(ln)
    if m and not (lo <= i + 1 <= hi):
        # find end of statement: first line (from i) that ends with ':= by' or ':=' or contains ' := by '
        j = i
        while j < n:
            s = lines[j].rstrip()
            if s.endswith(':= by') or s.endswith(':='):
                stmt_end = j; cut = s.rfind(':=')
                break
            k = s.find(' := by ')
            if k >= 0:
                stmt_end = j; cut = k + 1
                break
            j += 1
        else:
            out.append(ln); i += 1; continue
        # proof extends until next top-level line (column 0, not blank continuation)
        k = stmt_end + 1
        while k < n:
            t = lines[k]
            if t and not t[0].isspace() and TOP.match(t) and t.strip() != '':
                break
            k += 1
        stmt = lines[i:stmt_end] + [lines[stmt_end][:cut].rstrip()]
        stmt[0] = re.sub(r'^(private |protected )?(theorem|lemma) ', lambda mm: (mm.group(1) or '') + 'axiom ', stmt[0])
        out.extend(stmt)
        out.append('')
        i = k
        continue
    out.append(ln)
    i += 1
open(dst, 'w').write('\n'.join(out))
print('wrote', dst)
