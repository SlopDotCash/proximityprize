import os, sys
from audit_sources import imported_modules, module_name, source_path
if len(sys.argv) < 4:
    sys.exit("usage: in_root.py ROOT ROOT_MODULE TARGET [TARGET ...]")
ROOT=sys.argv[1]; root_mod=sys.argv[2]; targets=sys.argv[3:]
if not os.path.isdir(ROOT):
    sys.exit(f"root is not a directory: {ROOT}")
root_mod = module_name(root_mod)
requested = [(t, module_name(t)) for t in targets]
if not source_path(ROOT, root_mod).is_file():
    sys.exit(f"root module not found under root: {root_mod}")
seen=set(); stack=[root_mod]
while stack:
    m=stack.pop()
    if m in seen: continue
    seen.add(m)
    stack.extend(imported_modules(source_path(ROOT, m)))
for label, target in requested:
    print(label, target in seen)
print("closure size", len(seen))
