import sys, re, os
if len(sys.argv) != 3:
    sys.exit("usage: code_grep.py PATTERN FILELIST")
try:
    pat = re.compile(sys.argv[1])
except re.error as e:
    sys.exit(f"invalid pattern: {e}")
if not os.path.isfile(sys.argv[2]):
    sys.exit(f"not a file: {sys.argv[2]}")
files = [l.strip() for l in open(sys.argv[2]) if l.strip()]
if not files:
    sys.exit("file list is empty: nothing to grep")
for f in files:
    if not os.path.isfile(f):
        sys.exit(f"listed file not found: {f}")
def strip_comments(s):
    out=[];i=0;depth=0;n=len(s)
    while i<n:
        if s.startswith('/-',i):
            depth+=1;i+=2;continue
        if depth>0 and s.startswith('-/',i):
            depth-=1;i+=2;continue
        if depth>0:
            out.append('\n' if s[i]=='\n' else ' ');i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i)
            if j<0: break
            i=j;continue
        out.append(s[i]);i+=1
    return ''.join(out)
for f in files:
    s = strip_comments(open(f, encoding='utf-8').read())
    for ln, line in enumerate(s.split('\n'), 1):
        # skip string literal content crudely
        if pat.search(line):
            print(f"{f}:{ln}: {line.strip()[:200]}")
