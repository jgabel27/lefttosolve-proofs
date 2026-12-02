from functools import lru_cache
from itertools import combinations, product
import sys
import numpy as np
from scipy.optimize import linprog
from erdos811_three_marginals import types, neighbors, edges, edge_index, orbit, description
from erdos811_pair_supports import words

def mixed_examples(m,half,same=False,caps=(),limit=1,exact=False):
    H=set(half); reps={}; options={int(x) for mask in caps for x in orbit(mask)}
    @lru_cache(None)
    def restrict(u):
        if not options:return [u]
        out=[]
        for a in sorted({u&v for v in options},key=int.bit_count,reverse=True):
            if not any(a&v==a for v in out):out.append(a)
        return out
    def viable(u,v):
        U,V=neighbors(u),neighbors(v)
        return all(U[i]&V[j] or U[j]&V[i] for e,(i,j) in enumerate(edges) if m&(1<<e))
    for u,v in types(m):
        if u>v or not viable(u,v):continue
        for a,b in product(restrict(u),restrict(v)):
            if viable(a,b): reps[tuple(sorted((a,b)))]=None
    group=[p for p,img in enumerate(orbit(m)) if img==m and
           ({words[p][j] for j in H} in (H,set(range(6))-H))]
    @lru_cache(None)
    def images(u):return orbit(u)
    todo=set(reps);tried=0;found=[]
    while todo:
        u,v=min(todo); todo.difference_update(tuple(sorted((int(images(u)[p]),int(images(v)[p])))) for p in group)
        U,V=neighbors(u),neighbors(v)
        points=[(i,j,k) for i in range(6) for j in neighbors(m)[i] if ((i in H)==(j in H))==same for k in U[i]&V[j]]
        if not points:continue
        tests=[np.array([{i,j}==set(e) for i,j,k in points]) for z,e in enumerate(edges) if m&(1<<z)]
        tests+=[np.array([((i in H)==(k in H))==z for i,j,k in points]) for z in (True,False)]
        if any(not t.any() for t in tests):continue
        if exact:
            import z3
            sol=z3.SolverFor('QF_LRA');weights=[z3.Real(f'w_{j}') for j in range(len(points))]
            sol.add(*(w>=0 for w in weights))
            for a,k in product(range(3),range(6)):
                sol.add(sum(w for q,w in zip(points,weights) if q[a]==k)==1)
            sol.add(*(sum(w for inc,w in zip(t,weights) if inc)>0 for t in tests))
            status=sol.check();tried+=1
            if status==z3.unknown:raise RuntimeError(sol.reason_unknown())
            if status==z3.sat:
                found.append((u,v))
                if len(found)>=limit:break
            continue
        n=len(points);eq=np.zeros((18,n+1))
        for c,(i,j,k) in enumerate(points):eq[i,c]=eq[6+j,c]=eq[12+k,c]=1
        ub=np.c_[-np.array(tests,dtype=float),np.ones(len(tests))]
        res=linprog(np.r_[np.zeros(n),-1],A_eq=eq,b_eq=np.ones(18),A_ub=ub,b_ub=np.zeros(len(tests)),bounds=(0,None),method='highs')
        if res.status not in (0,2):raise ValueError(res.message)
        tried+=1
        if res.status==0 and -res.fun>1e-9:
            found.append((u,v,-res.fun,[(pt,round(mass,7)) for pt,mass in zip(points,res.x) if mass>1e-8]))
            if len(found)>=limit:break
    return tried,found

if __name__=='__main__':
    for k in map(int,sys.argv[1:]):
        h=next(set(i) for i in combinations(range(6),3) if all((a in i)!=(b in i) for j,(a,b) in enumerate(edges) if k&(1<<j)))
        n,f=mixed_examples(k,h,caps=(2012,5905,760,684))
        print(k,n,f[:1],flush=True)
