import os, re, sys
if len(sys.argv) < 4:
    sys.exit("usage: in_root.py ROOT ROOT_MODULE TARGET [TARGET ...]")
ROOT=sys.argv[1]; root_mod=sys.argv[2]; targets=sys.argv[3:]
if not os.path.isdir(ROOT):
    sys.exit(f"root is not a directory: {ROOT}")
for m in [root_mod, *targets]:
    if not m or any(not seg or seg in (".", "..") for seg in m.split(".")):
        sys.exit(f"invalid module name: {m!r}")
if not os.path.isfile(os.path.join(ROOT, *root_mod.split(".")) + ".lean"):
    sys.exit(f"root module not found under root: {root_mod}")
def strip_comments(s):
    out=[];i=0;depth=0;n=len(s)
    while i<n:
        if s.startswith('/-',i):
            depth+=1;i+=2;continue
        if depth>0 and s.startswith('-/',i):
            depth-=1;i+=2;continue
        if depth>0:
            i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i)
            if j<0: break
            i=j;continue
        out.append(s[i]);i+=1
    return ''.join(out)
imp_re = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)', re.M)
def path_of(m): return os.path.join(ROOT,*m.split('.'))+'.lean'
seen=set(); stack=[root_mod]
while stack:
    m=stack.pop()
    if m in seen: continue
    seen.add(m)
    p=path_of(m)
    if not os.path.exists(p): continue
    s=strip_comments(open(p,encoding='utf-8').read())
    for im in imp_re.findall(s): stack.append(im)
for t in targets:
    print(t, t in seen)
print("closure size", len(seen))
