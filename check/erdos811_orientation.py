import sys
from itertools import permutations
from erdos811_three_marginals import symmetric_optimize, representatives, orbit, neighbors, edges, edge_index
from erdos811_pair_supports import words, perm_edges, description

cells=[sum(1<<(6*i+j) for i,j in enumerate(p)) for p in words]
def cell_set(bits):return [(i,j) for i in range(6) for j in range(6) if bits&(1<<(6*i+j))]

def normalized(m,c):
    nums=[]; base=cell_set(c)
    for k,val in enumerate(orbit(m)):
        if val==m:
            p=words[k];nums.append(sum(1<<(6*p[i]+p[j]) for i,j in base))
            nums.append(sum(1<<(6*p[j]+p[i]) for i,j in base))
    return min(nums)

def minimal_orientations(m):
    options=[(int(bits),c) for bits,c in zip(perm_edges,cells) if int(bits)&~m==0]
    choices=[[pair for pair in options if pair[0]&(1<<i)] for i in range(15)]
    minimal=set(); seen=set()
    def search(done,s):
        if s in seen or any(z&s==z for z in minimal):return
        seen.add(s)
        if done==m:
            minimal.difference_update([z for z in minimal if z&s==s]);minimal.add(s);return
        pick=min((choices[k] for k in range(15) if (m^done)&(1<<k)),key=len)
        for eff,req in pick: search(done|eff,s|req)
    search(0,0)
    return sorted({normalized(m,s) for s in minimal})

if __name__=='__main__':
    caps={int(v) for c in (4060,5905,760,684) for v in orbit(c)}
    same={int(v) for v in orbit(5905)}
    cross={int(v) for v in orbit(4060)}
    modes=set(sys.argv[1:]); run='--full' in modes
    for m in sorted(representatives(),key=int.bit_count,reverse=True):
        if not any(m&s==m for s in caps) or any(m&s==m for s in same):continue
        iscross=any(m&s==m for s in cross)
        if iscross:
            typ,di=symmetric_optimize(m,'diagonal',hall=True)
            print('base',m,'diag',di,flush=True)
            if di is None or di<1e-8:continue
        if not run:continue
        opts=minimal_orientations(m)
        if iscross:
            opts=sorted({normalized(m,s|(1<<(7*i))) for s in opts for i in range(6)})
        left=[]
        for s in opts:
            typ,val=symmetric_optimize(m,hall=True,required=cell_set(s))
            if val is not None and val>1e-8: left.append(s);break
        print('orient',m,len(opts),left,flush=True)
