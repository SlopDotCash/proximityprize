import sys, re, os
pat = re.compile(sys.argv[1])
files = [l.strip() for l in open(sys.argv[2]) if l.strip()]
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
