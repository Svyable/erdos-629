import re,sys
from pathlib import Path
source=Path("SmallShore.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b",source,re.M):
    raise SystemExit("Forbidden proof token")
prefix="Erdos629.SmallShore."
expected={prefix+x for x in ("palette_budget_of_bad","bad_iff_transversal_blockers","universal_blocker_count","small_shore_choosable","sharp_graph_not_choosable","sharp_right_card","small_shore_choosable_iff")}
allowed={"propext","Classical.choice","Quot.sound"}
log=Path(sys.argv[1]).read_text()
pat=r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
seen=set()
for m in re.finditer(pat,log):
    name=m[1]; ax={x.strip() for x in (m[2] or "").split(",") if x.strip()}
    if name in seen or ax-allowed: raise SystemExit((name,ax))
    seen.add(name)
if seen!=expected or re.sub(pat,"",log).strip(): raise SystemExit(("audit mismatch",expected-seen,seen-expected,log))
print("PASS: seven exact declarations, standard axioms only")
