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

# Independent exhaustive bit-mask formulation, not the tuple-set test above.
def mask_choices(L):
    return product(*[[i for i in range(4) if l>>i&1] for l in L])
def mask_check(L,R,E,k):
    C=list(mask_choices(L))
    def blocked(f,r,e):
        s=0
        for i,c in enumerate(f):
            if e>>i&1: s|=1<<c
        return r&s==r
    bad=all(any(blocked(f,r,e) for r,e in zip(R,E)) for f in C)
    if bad:
        for P in range(16):
            need(k+sum(bool(l&P) for l in L)<=len(L)+P.bit_count(),"mask palette budget")
    if len(L)==k:
        disjoint=all(not(a&b) for a,b in combinations(L,2))
        def full(f):
            s=0
            for c in f: s|=1<<c
            return any(e==(1<<k)-1 and r==s for r,e in zip(R,E))
        need(bad==(disjoint and all(full(f) for f in C)),"mask structural equivalence")
        if bad: need(sum(e==(1<<k)-1 for e in E)>=k**k,"mask universal count")
    return bad
A=[m for m in range(16) if m.bit_count()==2]
n=b=0
for L in product(A,repeat=2):
    for R in combinations(A,4):
        for E in product(range(4),repeat=4):
            n+=1
            b+=mask_check(L,R,E,2)
need((n,b)==(138240,6),"mask counts")
B=[m for m in range(8) if m.bit_count()==2]
n3=b3=0
for L in product(B,repeat=3):
    for R in product(B,repeat=3):
        n3+=1
        b3+=mask_check(L,R,[7]*3,2)
need((n3,b3)==(729,36),"larger-shore counts")
print(f"PASS: {n} missing-edge cases ({b} bad), {n3} larger-shore cases ({b3} bad)")
