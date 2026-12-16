#!/usr/bin/env python3
"""DEBUG ONLY.  Copy a Lean file so that every multi-line tactic proof of a theorem/lemma is
wrapped in `shortcatch`, a tactic that runs the original proof and, if it fails, turns every
error into ONE short warning line `SHORTERR ...` and admits the goal.  A deliberate error is
appended so the throttled wrapper prints the (short) output.  Output never lands anywhere."""
import re, sys

HEADER = r'''
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Lean Elab Tactic Meta in
syntax (name := shortcatchTac) "shortcatch " tacticSeq : tactic

open Lean Elab Tactic Meta in
@[tactic shortcatchTac] def evalShortcatchDbg : Tactic := fun stx => do
  let t := stx[1]
  let gs ← getGoals
  let s ← Tactic.saveState
  let log0 ← Core.getMessageLog
  Core.setMessageLog {}
  let mut notes : Array String := #[]
  try
    Term.withoutErrToSorry (evalTactic t)
    let rest ← getUnsolvedGoals
    unless rest.isEmpty do
      notes := notes.push s!"unsolved goals ({rest.length}) at end of main block"
  catch e =>
    let mut posStr := "?"
    match e with
    | .error ref _ =>
      match ref.getPos? with
      | some p =>
        let pp := (← getFileMap).toPosition p
        posStr := s!"{pp.line}:{pp.column}"
      | none => pure ()
    | _ => pure ()
    let msg ← e.toMessageData.toString
    notes := notes.push s!"{posStr}: EXC {(" ⏎ ".intercalate (msg.splitOn "\n")).take 700}"
  let log1 ← Core.getMessageLog
  for m in log1.toList do
    if m.severity == .error then
      let str ← m.data.toString
      notes := notes.push s!"{m.pos.line}:{m.pos.column}: {(" ⏎ ".intercalate (str.splitOn "\n")).take 700}"
  if notes.isEmpty then
    Core.setMessageLog log0
  else
    s.restore
    Core.setMessageLog log0
    logWarning m!"SHORTERR {" || ".intercalate notes.toList}"
    for g in gs do
      g.admit
'''

# Refuse a destination that is the source itself (the debug copy
# would overwrite the tracked file), extra arguments, and a source
# with no import line to anchor the header to (max() tracebacked).
if len(sys.argv) != 3:
    sys.exit("usage: shortcatch.py SRC DST")
src, dst = sys.argv[1], sys.argv[2]
import os
if os.path.realpath(src) == os.path.realpath(dst):
    sys.exit(f"DST must differ from SRC, refusing to overwrite {src}")
if os.path.lexists(dst) and (
        os.path.islink(dst) or not os.path.isfile(dst) or os.stat(dst).st_nlink > 1):
    sys.exit(f"DST must be an unlinked regular file: {dst}")
if not dst or not os.path.isdir(os.path.dirname(dst) or "."):
    sys.exit("usage: shortcatch.py SRC DST")
try:
    with open(src, encoding="utf-8") as source:
        lines = source.read().split('\n')
except (OSError, UnicodeError) as error:
    sys.exit(f"cannot read SRC {src}: {error}")
TOP = re.compile(r'^(theorem|lemma|private|protected|def|noncomputable|abbrev|instance|structure|'
                 r'class|end|section|namespace|open|variable|set_option|#print|/--|/-!|@\[|example|'
                 r'omit|include|attribute|universe|local|scoped|termination_by|decreasing_by)')
DECL = re.compile(r'^(private |protected )?(theorem|lemma) ')
out = []
i, n = 0, len(lines)
# insert `import Lean` and header after the import block
import_lines = [idx for idx, l in enumerate(lines) if l.startswith('import ')]
if not import_lines:
    sys.exit(f"SRC has no import line to anchor the debug header to: {src}")
last_import = max(import_lines)
wrapped = 0
while i < n:
    ln = lines[i]
    if i == last_import:
        out.append(ln)
        out.append('import Lean')
        out.append(HEADER)
        i += 1
        continue
    if ln.startswith('#print axioms'):
        i += 1
        continue
    if DECL.match(ln):
        j = i
        found = False
        while j < n and j < i + 60:
            s = lines[j].rstrip()
            if s.endswith(':= by'):
                found = True
                break
            if j > i and lines[j] and not lines[j][0].isspace():
                break
            j += 1
        if found:
            k = j + 1
            while k < n:
                t = lines[k]
                if t and not t[0].isspace() and TOP.match(t):
                    break
                k += 1
            out.extend(lines[i:j + 1])
            out.append('  shortcatch')
            for t in lines[j + 1:k]:
                out.append(('  ' + t) if t.strip() else t)
            wrapped += 1
            i = k
            continue
    out.append(ln)
    i += 1
out.append('')
out.append('example : (1 : Nat) = 2 := rfl -- DELIBERATE_DEBUG_ERROR')
try:
    open(dst, 'w').write('\n'.join(out))
except OSError as error:
    sys.exit(f"cannot write DST {dst}: {error}")
print('wrote', dst, 'wrapped', wrapped)
