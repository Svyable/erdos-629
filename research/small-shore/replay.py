from itertools import combinations,product
def need(x,msg):
    if not x: raise RuntimeError(msg)
def bad(L,R,E):
    return all(any(set(r)<= {f[i] for i in range(len(L)) if E[i][j]}
                   for j,r in enumerate(R)) for f in product(*L))
def check(k,L,R,E):
    b=bad(L,R,E)
    if b:
        for m in range(1<<len(set().union(*map(set,L)))):
            C=sorted(set().union(*map(set,L)))
            P={c for i,c in enumerate(C) if m>>i&1}
            need(k+sum(bool(set(l)&P) for l in L)<=len(L)+len(P),"palette budget")
        if len(L)==k:
            need(all(not(set(x)&set(y)) for x,y in combinations(L,2)),"left disjointness")
            for f in product(*L):
                need(any(all(row[j] for row in E) and set(r)==set(f) for j,r in enumerate(R)),"full blocker")
            need(sum(all(row[j] for row in E) for j in range(len(R)))>=k**k,"universal count")
    return b
n=0
lists=list(combinations(range(4),2))
for L in product(lists,repeat=2):
    for R in combinations(lists,3):
        E=[[True]*len(R) for _ in L]
        need(not check(2,L,R,E),"K2,3")
        n+=1
for k in range(1,5):
    L=[tuple(range(i*k,(i+1)*k)) for i in range(k)]
    R=list(product(*L)); E=[[True]*len(R) for _ in L]
    need(bad(L,R,E),"sharp positive")
    # A deleted right list leaves its transversal available.
    need(not bad(L,R[:-1],[row[:-1] for row in E]),"one fewer right vertex")
    # At exact capacity a single missing cross edge frees that transversal.
    E[0][0]=False
    need(not bad(L,R,E),"missing adjacency falsifier")
print(f"PASS: {n} exhaustive two-list systems and sharp controls k=1..4")
