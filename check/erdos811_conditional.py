from functools import lru_cache
from itertools import product
import sys
import numpy as np
from scipy.optimize import linprog
from erdos811_three_marginals import types, edges, neighbors, edge_index, orbit, description

def bridges(mask):
    out=[]
    for k,(i,j) in enumerate(edges):
        if not mask&(1<<k):continue
        ns=neighbors(mask^(1<<k));seen={i}
        for _ in range(5): seen |= set.union(*(ns[x] for x in seen))
        if j not in seen:out.append((i,j))
    return set(out)

def conditional(mask,caps=(),directed=None):
    if caps:
        options={int(v) for c in caps for v in orbit(c)}
        @lru_cache(None)
        def restrict(u):
            found=[]
            for a in sorted({u&v for v in options},key=int.bit_count,reverse=True):
                if not any(a&b==a for b in found):found.append(a)
            return found
    else:
        def restrict(u):return [u]
    directed=directed or []
    singles=set(directed);pairs=[];br=bridges(mask)
    for k,(i,j) in enumerate(edges):
        if not mask&(1<<k):continue
        if (i,j) in br: singles.update([(i,j),(j,i)])
        if (i,j) not in singles and (j,i) not in singles:pairs.append((i,j))
    requirements=[(i,j,True) for i,j in sorted(singles)]+[(i,j,False) for i,j in pairs]
    @lru_cache(None)
    def masks(u):return tuple(sum(1<<j for j in block) for block in neighbors(u))
    def allowed(u,v,i,j,d):
        U,V=masks(u),masks(v)
        return U[i]&V[j] if d else (U[i]&V[j]) | (U[j]&V[i])
    spectra=set()
    for u,v in types(mask):
        if not all(allowed(u,v,*t) for t in requirements):continue
        for a,b in product(restrict(u),restrict(v)):
            spec=tuple(allowed(a,b,*t) for t in requirements)
            if all(spec):spectra.add(spec)
    if not spectra:return 0,False
    # The weights on link types total one and must be able to supply
    # the uniform palette separately at every positive root color pair.
    s=np.array(list(spectra),dtype=np.uint8).T
    A=[];rhs=[];unique=set()
    for column in s:
        for L in range(1,63):
            row=(column&L)!=0
            if row.all():continue
            if not row.any():return len(spectra),False
            key=(np.packbits(row).tobytes(),L.bit_count())
            if key not in unique:unique.add(key);A.append(row);rhs.append(L.bit_count()/6)
    n=len(spectra)
    res=linprog(np.zeros(n),A_ub=-np.array(A,dtype=float) if A else None,b_ub=-np.array(rhs) if rhs else None,
                A_eq=np.ones((1,n)),b_eq=[1],bounds=(0,None),method='highs')
    if res.status not in (0,2):raise ValueError(res.message)
    return n,res.status==0

if __name__=='__main__':
    for arg in sys.argv[1:]:
        m=int(arg);print(m,conditional(m,(4060,5907,684)),flush=True)
