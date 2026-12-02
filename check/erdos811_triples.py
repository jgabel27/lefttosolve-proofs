from itertools import product
from functools import lru_cache
import sys
import numpy as np
from scipy.optimize import linprog
from erdos811_pair_supports import edges, edge_index, orbit, words
from erdos811_three_marginals import neighbors

def exact_pairs(m,half,same,caps,required_points=(),required_pairs=(),low_trace=False,exact=False):
    opts={int(z) for c in caps for z in orbit(c)}
    subs={0}
    for c in opts:
        u=c
        while u:subs.add(u);u=(u-1)&c
    base=[q for q in product(range(6),repeat=3) if q[1] in neighbors(m)[q[0]] and (half is None or ((q[0] in half)==(q[1] in half))==same)]
    n=len(base);univ=(1<<n)-1
    def mask(f):return sum(1<<j for j,q in enumerate(base) if f(q))
    tests={}
    for (a,b) in ((0,1),(0,2),(1,2)):
        for i,e in enumerate(edges):tests[a,b,i]=mask(lambda q:{q[a],q[b]}==set(e))
    coord=[mask(lambda q:q[a]==i) for a in range(3) for i in range(6)]
    first=[tests[0,1,i] for i in range(15) if m&(1<<i)]
    if half is not None:
        sig=mask(lambda q:(q[0] in half)==(q[2] in half));first+=[sig,univ^sig]
    first.extend(mask(lambda q:q==r) for r in required_points)
    first.extend(mask(lambda q:q[:2]==r) for r in required_pairs)
    @lru_cache(None)
    def test_masks(a,b,u):return [tests[a,b,i] for i in range(15) if u&(1<<i)]
    @lru_cache(None)
    def allowed(a,b,u):return univ^sum(test_masks(a,b,32767^u))
    conflicts=[]
    for e in edges:
        c=0
        for j,f in enumerate(edges):
            rem=tuple(sorted(set(range(6))-set(e)-set(f)))
            if len(rem)==2 and m&(1<<edge_index[rem]): c|=1<<j
        conflicts.append(c)
    max_v={0:32767}
    for u in sorted(subs-{0}):max_v[u]=max_v[u&(u-1)] & ~conflicts[(u&-u).bit_length()-1]
    group=[p for p,x in enumerate(orbit(m)) if x==m and (half is None or {words[p][i] for i in half} in (half,set(range(6))-half))
           and all({tuple(words[p][i] for i in q) for q in req}==set(req) for req in (required_points,required_pairs))]
    swap=all({(q[1],q[0])+q[2:] for q in req}==set(req) for req in (required_points,required_pairs))
    images={u:[int(z) for z in orbit(u)[group]] for u in subs}
    seen=set();test=0;feasible=0
    for u in sorted(subs):
        if u!=min(images[u]):continue
        a=allowed(0,2,u);vmax=max_v[u]
        for v in subs:
            if v&vmax!=v or (u,v) in seen:continue
            for x,y in zip(images[u],images[v]):
                seen.add((x,y))
                if swap:seen.add((y,x))
            s=a&allowed(1,2,v);req=first+test_masks(0,2,u)+test_masks(1,2,v)
            if any(not t&s for t in req+coord):continue
            idx=[i for i in range(n) if s&(1<<i)];test+=1
            if exact:
                import z3
                sol=z3.SolverFor('QF_LRA')
                mass=[z3.Real(f't_{i}') for i in idx]
                def measure(e):return sum(w for w,i in zip(mass,idx) if e&(1<<i))
                sol.add(*(w>=0 for w in mass))
                sol.add(*(measure(e)==1 for e in coord))
                sol.add(*(measure(e)>0 for e in req))
                if low_trace:sol.add(measure(mask(lambda q:q[0]==q[1]))<1)
                status=sol.check()
                if status==z3.unknown:raise ValueError(sol.reason_unknown())
                if status==z3.sat:
                    feasible+=1;yield (u,v,[base[i] for i in idx],[])
                continue
            eq=np.array([[int(bool(t&(1<<i))) for i in idx]+[0] for t in coord],dtype=float)
            ub=np.array([[-int(bool(t&(1<<i))) for i in idx]+[1] for t in req],dtype=float)
            rhs=np.zeros(len(req))
            if low_trace:
                ub=np.r_[ub,[[int(base[i][0]==base[i][1]) for i in idx]+[1]]];rhs=np.r_[rhs,1]
            r=linprog(np.r_[np.zeros(len(idx)),-1],A_eq=eq,b_eq=np.ones(18),A_ub=ub,b_ub=rhs,bounds=(0,None),method='highs')
            if r.status not in (0,2):raise ValueError(r.message)
            if r.status==0 and -r.fun>1e-8:
                feasible+=1;yield (u,v,[base[i] for i in idx],[(base[i],float(w)) for i,w in zip(idx,r.x) if w>1e-8])
    print('root',m,'tested',test,'feasible',feasible,file=sys.stderr,flush=True)

if __name__=='__main__':
    import json
    m=int(sys.argv[1]);h={0,1,2} if m==1884 else {0,1,5}
    for row in exact_pairs(m,h,m!=1884,(662,684,920,1884,5905)):
        print(json.dumps(row,separators=(',',':')),flush=True)
