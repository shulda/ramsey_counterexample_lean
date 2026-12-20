"""Check reachability of the entire project from its public import."""
from pathlib import Path
import re
import sys

sources = {str(p.with_suffix("")).replace("/", "."): p
           for p in (Path("TwoTrees.lean"), *Path("TwoTrees").rglob("*.lean"))}
roots = set()
seen = set()
queue = ["TwoTrees"]
while queue:
    name = queue.pop()
    if name in seen:
        continue
    seen.add(name)
    src = sources[name].read_text()
    for mod in re.findall(r"^import\s+([\w.]+)", src, re.M):
        if mod.startswith("TwoTrees."):
            queue.append(mod)
        elif mod.startswith("Mathlib."):
            roots.add(mod)
        else:
            sys.exit(f"Review unexpected import in {name}: {mod}")
if missing := set(sources) - seen:
    sys.exit(f"Not reachable from TwoTrees.lean: {sorted(missing)}")
for p in (*sources.values(), Path("Tests.lean"), Path("Audit.lean"), Path("CheckAll.lean")):
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",
                 p.read_text()):
        sys.exit(f"Review forbidden proof shortcut in {p}")
if "--mathlib-roots" in sys.argv:
    print(*sorted(roots), sep="\n")
else:
    print(f"All {len(seen)} library modules reachable from TwoTrees.lean.")
