from itertools import combinations, permutations
import sys
import numpy as np
words = list(permutations(range(6)))
rows = np.array(words,dtype=np.int16)

edges = list(combinations(range(6), 2))
edge_index = {e:i for i,e in enumerate(edges)}
all_edges = 2**15-1
perm_edges = np.zeros(720, dtype=np.uint16)
movement = np.count_nonzero(rows != np.arange(6), axis=1)
for p, word in enumerate(words):
    for i,j in enumerate(word):
        if i != j:
            perm_edges[p] |= 1 << edge_index[tuple(sorted((i,j)))]

# An edge of a prescribed pair of anchors is forbidden if the two
# permutation exhibits of their links to the third anchor complete it.
forbidden = np.zeros((720,720), dtype=np.uint16)
for i,e in enumerate(edges):
    for j,f in enumerate(edges):
        remaining = tuple(sorted(set(range(6))-set(e)-set(f)))
        if len(remaining) == 2:
            p = (perm_edges & (1<<i)) != 0
            q = (perm_edges & (1<<j)) != 0
            forbidden |= (p[:,None] & q[None,:]).astype(np.uint16) << edge_index[remaining]

action = np.array([[1 << edge_index[tuple(sorted((p[i],p[j])))] for i,j in edges] for p in words], dtype=np.uint16)
def orbit(mask):
    return np.sum(action[:,[i for i in range(15) if mask & (1<<i)]], axis=1, dtype=np.uint16)

def representatives():
    unseen = set(range(1<<15))
    while unseen:
        mask = min(unseen)
        unseen.difference_update(map(int, orbit(mask)))
        yield mask

def description(mask):
    return ' '.join(str(i)+str(j) for k,(i,j) in enumerate(edges) if mask&(1<<k))

def maximal_masks(mask_set):
    return [m for m in mask_set if all((m | (1<<i)) not in mask_set for i in range(15) if not m&(1<<i))]

def feasible(mask):
    from scipy.optimize import linprog
    # Average q,r, exchange directions (passes to inverse permutations),
    # and conjugate by automorphisms of the prescribed support graph.
    autos = rows[orbit(mask)==mask]
    remaining = set(combinations(range(6),2)) | {(i,i) for i in range(6)}
    counts=[]; targets=[]
    while remaining:
        i,j=min(remaining)
        orb={tuple(sorted((int(p[i]),int(p[j])))) for p in autos}
        remaining-=orb
        cnt=np.zeros(720,dtype=np.int8)
        for a,b in orb:
            cnt+=(rows[:,a]==b)
            if a!=b: cnt+=(rows[:,b]==a)
        counts.append(cnt); targets.append(len(orb)*(1 if i==j else 2)/3)
    q,r=np.where(np.triu((forbidden&mask)==0))
    vectors=np.array(counts,dtype=np.int8).T
    # Remove repeated vectors before passing the equality system to HiGHS.
    merged=np.ascontiguousarray(vectors[q]+vectors[r]); width=merged.shape[1]
    unique=np.unique(merged.view(np.dtype((np.void,width)))).view(np.int8).reshape(-1,width)
    res=linprog(np.zeros(len(unique)),A_eq=unique.T,b_eq=targets,bounds=(0,None),method='highs')
    if res.status not in (0,2): raise ValueError(res.message)
    return res.status==0

if __name__ == '__main__':
    if '--certificate' in sys.argv:
        for star in (True,False):
            mask=sum(1<<k for k,(i,j) in enumerate(edges) if (j!=5 if star else j>=3))
            def weight(i,j):
                if i==j: return -3
                if star: return 3 if 5 in (i,j) else 1
                return 3 if max(i,j)<3 else 1 if min(i,j)>=3 else 2
            w=np.array([sum(weight(i,j) for i,j in enumerate(p)) for p in words])
            bound=int(np.max((w[:,None]+w[None,:])[(forbidden&mask)==0]))
            expected_numerator=sum(weight(i,j) for i in range(6) for j in range(6))
            print('star' if star else 'triangle',bound,'mean numerator over 3',expected_numerator)
            assert bound==(4 if star else 8) and 3*bound<expected_numerator
        raise SystemExit
    passed=set(); mm=movement[:,None]+movement[None,:]; best=forbidden[mm>=10]
    for m in representatives():
        if np.any((best & m)==0): passed.update(map(int,orbit(m)))
    if '--lp' in sys.argv:
        for m in representatives():
            if m not in passed: continue
            if not feasible(m): passed.difference_update(map(int,orbit(m)))
    for m in maximal_masks(passed):
        if m==min(orbit(m)): print(m,description(m))
