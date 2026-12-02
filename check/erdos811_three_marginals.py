from functools import lru_cache
from itertools import product
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from erdos811_pair_supports import edges, edge_index, all_edges, representatives, orbit, description

@lru_cache(None)
def neighbors(mask):
    return [{i} | {j for j in range(6) if i!=j and mask & (1<<edge_index[tuple(sorted((i,j)))])} for i in range(6)]

def types(mask):
    conf=[]
    for e in edges:
        c=0
        for j,f in enumerate(edges):
            remain=tuple(sorted(set(range(6))-set(e)-set(f)))
            if len(remain)==2 and mask&(1<<edge_index[remain]): c|=1<<j
        conf.append(c)
    expanded=[0]*(1<<15)
    for i in range(1,1<<15): expanded[i]=expanded[i&(i-1)] | conf[(i&-i).bit_length()-1]
    for u in range(1<<15):
        v=all_edges^expanded[u]
        if u==(all_edges^expanded[v]): yield u,v

def optimize(mask, base=None):
    # h_t(i,j,k) has total 6, so each single-label marginal globally is 1.
    rows=[]; cols=[]; vals=[]; rhs=[]; var=0
    def equation():
        rhs.append(0.0);return len(rhs)-1
    def add(r,c,value):
        rows.append(r);cols.append(c);vals.append(value)
    basecells=[(i,j) for i in range(6) for j in neighbors(mask)[i] if base is None or base[i,j]>0]
    masses={ij:n for n,ij in enumerate(basecells)}; var=len(masses)
    total=equation(); rhs[total]=6
    balance={}
    for (i,j),m in masses.items():
        add(total,m,1)
        if base is not None:
            eq=equation();add(eq,m,1);rhs[eq]=base[i,j]
        for k in range(6):
            eq=equation();balance[i,j,k]=eq;add(eq,m,-1/6)
    if base is None:
        # Positive common lower bound for all claimed undirected edges.
        lo=var;var+=1
        for i,j in edges:
            if (i,j) not in masses: continue
            eq=equation();add(eq,masses[i,j],1);add(eq,masses[j,i],1);add(eq,lo,-1)
            add(eq,var,-1);var+=1
    count=0
    for u,v in types(mask):
        U,V=neighbors(u),neighbors(v)
        if base is None:
            if any(not ((U[i]&V[j]) | (U[j]&V[i])) for i,j in edges if j in neighbors(mask)[i]): continue
        elif any(not U[i]&V[j] for i,j in basecells): continue
        count+=1
        block=[[equation() for i in range(6)] for z in range(3)]
        w=var;var+=1
        for level in block:
            for eq in level: add(eq,w,-1)
        fixed={}
        if base is not None:
            for i,j in basecells:
                eq=equation();fixed[i,j]=eq;add(eq,w,-base[i,j])
        for i,j in basecells:
            for k in U[i]&V[j]:
                add(block[0][i],var,1);add(block[1][j],var,1);add(block[2][k],var,1)
                add(balance[i,j,k],var,1)
                if fixed: add(fixed[i,j],var,1)
                var+=1
    A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),var)).tocsr()
    c=np.zeros(var)
    if base is None: c[lo]=-1
    res=linprog(c,A_eq=A,b_eq=rhs,bounds=(0,None),method='highs')
    if res.status not in (0,2): raise ValueError(res.message)
    return count,None if res.status==2 else -res.fun

def symmetric_optimize(mask,objective='support',certificate=False,caps=(),hall=False,subgraph=False,required=(),mixed=None,root_edge=None):
    # Use exact finite symmetries to keep the equality system small enough
    # for repeatable primal/dual checks independent of degenerate bases.
    from erdos811_pair_supports import words
    from fractions import Fraction
    def ratio(a,b):return Fraction(a,b) if certificate else a/b
    perms=list(np.flatnonzero(orbit(mask)==mask))
    group=[(int(p),s) for p in perms for s in (False,True)]
    @lru_cache(None)
    def images(m):return orbit(m)
    def on_type(g,t):
        p,s=g; u,v=t
        a,b=int(images(u)[p]),int(images(v)[p]); return (b,a) if s else (a,b)
    def on_cell(g,t):
        p,s=g;i,j,*k=t;a,b=words[p][i],words[p][j]
        return ((b,a) if s else (a,b))+tuple(words[p][z] for z in k)
    required=set(required)
    if required:group=[g for g in group if {on_cell(g,t) for t in required}==required]
    if root_edge is not None:group=[(p,s) for p,s in group if words[p][root_edge]==root_edge]
    if mixed:
        half,same=mixed;half=set(half)
        group=[(p,sw) for p,sw in group if {words[p][i] for i in half} in (half,set(range(6))-half)]
    def on_position(g,t):
        p,s=g; axis,i=t
        return (1-axis if s and axis!=2 else axis,words[p][i])
    def classes(items,syms,act):
        todo=set(items); indx={}; sizes=[]; reps=[]
        while todo:
            t=min(todo);cl={act(g,t) for g in syms};k=len(reps)
            reps.append(t);sizes.append(len(cl));todo-=cl
            for v in cl: indx[v]=k
        return reps,sizes,indx
    if subgraph and hall:raise ValueError('bridge constraints require an exact graph')
    basecells=[(i,j) for i in range(6) for j in (range(6) if subgraph else neighbors(mask)[i])]
    if mixed:basecells=[(i,j) for i,j in basecells if ((i in half)==(j in half))==same]
    basereps,basecounts,basegroup=classes(basecells,group,on_cell)
    triples=[(i,j,k) for i,j in basecells for k in range(6)]
    trireps,tricounts,trigroup=classes(triples,group,on_cell)
    def viable(u,v):
        return (all(neighbors(u)[i]&neighbors(v)[j] for i,j in required) and
                all((neighbors(u)[i]&neighbors(v)[j]) or (neighbors(u)[j]&neighbors(v)[i])
                    for i,j in edges if j in neighbors(mask)[i]))
    alltypes=[(u,v) for u,v in types(mask) if viable(u,v)]
    if caps:
        available={int(y) for c in caps for y in orbit(c)}
        @lru_cache(None)
        def restrict(u):
            found=[]
            for z in sorted({u&c for c in available},key=int.bit_count,reverse=True):
                if not any(z&v==z for v in found): found.append(z)
            return found
        alltypes={(a,b) for u,v in alltypes for a in restrict(u) for b in restrict(v) if viable(a,b)}
    reps,_,_=classes(alltypes,group,on_type)
    cols=[]; rows=[]; coeff=[]; rhs=[]
    def eq(b=0):rhs.append(b);return len(rhs)-1
    def add(r,c,v):rows.append(r);cols.append(c);coeff.append(v)
    nbas=len(basereps);nvar=nbas+1;lo=nbas
    r=eq(6)
    for i in range(nbas):add(r,i,1)
    conditions={tuple(sorted((basegroup[a,b],basegroup[b,a]))) for a,b in edges if b in neighbors(mask)[a]}
    conditions.update((basegroup[a,b],) for a,b in required)
    for cond in sorted(conditions):
        r=eq()
        for i in cond:add(r,i,ratio(1,basecounts[i]))
        add(r,lo,-1);add(r,nvar,-1);nvar+=1
    global_eq=[]
    for i,j,k in trireps:
        r=eq();global_eq.append(r);b=basegroup[i,j];t=trigroup[i,j,k]
        add(r,b,ratio(-tricounts[t],6*basecounts[b]))
    type_weights=[];mixvars=[]
    for u,v in reps:
        stabilizer=[g for g in group if on_type(g,(u,v))==(u,v)]
        pos,sz,ix=classes(product(range(3),range(6)),stabilizer,on_position)
        local=[eq() for _ in pos]
        type_weights.append(nvar)
        for i,s in enumerate(sz):add(local[i],nvar,-s)
        nvar+=1
        support=[(i,j,k) for i,j in basecells for k in neighbors(u)[i]&neighbors(v)[j]]
        cells,_,_=classes(support,stabilizer,on_cell)
        if mixed:
            mix_eq=[eq(),eq()];mixvars.append(nvar)
            for r in mix_eq:add(r,nvar,-1)
            nvar+=1
            for r in mix_eq:add(r,nvar,-1);nvar+=1
            swap_half=not same and any(sw for p,sw in stabilizer)
        for cell in cells:
            for axis,i in enumerate(cell):add(local[ix[axis,i]],nvar,1)
            add(global_eq[trigroup[cell]],nvar,1)
            if mixed:
                if swap_half:
                    for r in mix_eq:add(r,nvar,ratio(1,2))
                else:add(mix_eq[int((cell[0] in half)==(cell[2] in half))],nvar,1)
            nvar+=1
    if mixed:
        r=eq()
        for q in mixvars:add(r,q,1)
        add(r,lo,-1);add(r,nvar,-1);nvar+=1
    if root_edge is not None:
        root_eq=[]
        for b in range(nbas):
            r=eq();root_eq.append(r);add(r,b,ratio(-1,6))
        for t,w in zip(reps,type_weights):
            u,v=t;U,V=neighbors(u),neighbors(v)
            actual=[(i,j) for i,j in basecells if root_edge in U[j] and root_edge in V[i]]
            stab=[g for g in group if on_type(g,t)==t]
            r=eq();add(r,w,-1)
            for ij in classes(actual,stab,on_cell)[0]:
                add(r,nvar,1);add(root_eq[basegroup[ij]],nvar,1);nvar+=1
    if hall:
        from erdos811_conditional import bridges
        bridge=bridges(mask);req={(i,j,True) for i,j in required}
        for i,j in edges:
            if j not in neighbors(mask)[i]:continue
            if (i,j) not in bridge and ((i,j) in required or (j,i) in required):continue
            req.add((i,j,(i,j) in bridge))
            if (i,j) in bridge:req.add((j,i,True))
        events={(i,j,d,l) for i,j,d in req for l in range(1,63)}
        masks={u:[sum(1<<k for k in z) for z in neighbors(u)] for pair in reps for u in pair}
        unique=set()
        while events:
            i,j,d,l=min(events); terms=set()
            for p,sw in group:
                a,b=words[p][i],words[p][j]
                if sw:a,b=b,a
                if not d and a>b:a,b=b,a
                new_l=sum(1<<words[p][k] for k in range(6) if l&(1<<k));terms.add((a,b,d,new_l))
            events-=terms
            co=[]
            for u,v in reps:
                U,V=masks[u],masks[v];n=0
                for a,b,di,z in terms:
                    allowed=U[a]&V[b]
                    if not di:allowed|=U[b]&V[a]
                    n+=bool(allowed&z)
                co.append(n)
            if min(co)==len(terms):continue
            key=(tuple(co),len(terms),l.bit_count())
            if key in unique:continue
            unique.add(key);r=eq(ratio(len(terms)*l.bit_count(),6))
            for c0,var0 in zip(co,type_weights):
                if c0:add(r,var0,c0)
            add(r,nvar,-1);nvar+=1
    A=coo_matrix((np.asarray(coeff,dtype=float),(rows,cols)),shape=(len(rhs),nvar)).tocsr()
    c=np.zeros(nvar)
    if objective=='support': c[lo]=-1
    elif objective=='diagonal':
        for i,(a,b) in enumerate(basereps): c[i]=-int(a==b)
    else: raise ValueError(objective)
    if certificate:
        from math import lcm
        # Build the audited matrix directly from rational coefficient
        # insertions, including repetitions that hit the same position.
        exact_cols=[{} for _ in range(nvar)]
        for row,col,v in zip(rows,cols,coeff):
            assert isinstance(v,(int,Fraction)),(row,col,v)
            exact_cols[col][row]=exact_cols[col].get(row,0)+v
        rhs_dual=[];ir=[];ic=[];iv=[]
        for col,entries in enumerate(exact_cols):
            unit=lcm(*(v.denominator for v in entries.values()))
            exact_cols[col]=[(r,int(v*unit)) for r,v in entries.items() if v]
            for r,v in exact_cols[col]:ir.append(r);ic.append(col);iv.append(v)
            rhs_dual.append(int(c[col])*unit)
        exact_rhs=[Fraction(b) for b in rhs]
        def valid(y):
            if len(y)!=len(rhs):return False
            if sum(a*b for a,b in zip(exact_rhs,y))<0:return False
            for entries,target in zip(exact_cols,rhs_dual):
                if sum(v*y[r] for r,v in entries)>target:return False
            return True
        if isinstance(certificate,list):return valid([Fraction(v) for v in certificate])
        E=coo_matrix((iv,(ir,ic)),shape=(len(rhs),nvar),dtype=float).tocsc()
        rhs=np.array(rhs,dtype=float)
        from scipy.sparse import vstack,hstack,csr_matrix
        inequalities=vstack([E.T,csr_matrix([-np.array(rhs)])],format='csr')
        for margin in (1,0):
            d=linprog(np.zeros(len(rhs)),A_ub=inequalities,b_ub=np.r_[np.array(rhs_dual)-margin,-margin],
                      bounds=(None,None),method='highs')
            if d.status!=0:continue
            for denom in [64,1024,16384,1000000]:
                y=[Fraction(float(x)).limit_denominator(denom) for x in d.x]
                if valid(y):return [str(x) for x in y]
        splitmat=hstack([inequalities,-inequalities],format='csr')
        d=linprog(np.ones(2*len(rhs)),A_ub=splitmat,b_ub=np.r_[rhs_dual,0],bounds=(0,None),method='highs')
        near=None
        if d.status==0:
            near=d.x[:len(rhs)]-d.x[len(rhs):]
            for denom in (64,4096,1000000):
                candidate=[Fraction(float(x)).limit_denominator(denom) for x in near]
                if valid(candidate):return [str(x) for x in candidate]
        import z3
        y=[z3.Real(f'y_{i}') for i in range(len(rhs))]
        s=z3.SolverFor('QF_LRA');s.set(timeout=30000)
        s.add(sum(z3.RealVal(str(co))*y[i] for i,co in enumerate(exact_rhs) if co)>=0)
        for col,target in enumerate(rhs_dual):
            ix=range(E.indptr[col],E.indptr[col+1]);s.add(sum(int(E.data[j])*y[E.indices[j]] for j in ix)<=target)
        if near is not None:
            s.push()
            for i,z in enumerate(near):
                if abs(z)<1e-9:s.add(y[i]==0)
            if s.check()==z3.sat:
                model=s.model();ans=[model.eval(x,model_completion=True).as_fraction() for x in y]
                assert valid(ans);return [str(x) for x in ans]
            s.pop()
        if s.check()!=z3.sat:return None
        model=s.model();y=[model.eval(x,model_completion=True).as_fraction() for x in y]
        assert valid(y);return [str(x) for x in y]
    for method in ('highs','highs-ipm'):
        res=linprog(c,A_eq=A,b_eq=rhs,bounds=(0,None),method=method)
        if res.status in (0,2):return len(reps),None if res.status==2 else -res.fun
    raise ValueError((mask,res.message))

if __name__=='__main__':
    if '--classify' in sys.argv:
        with_hall='--hall' in sys.argv
        accepted=[]; result={}; seen=set(); layer={5907,684,4060} if with_hall else {15871}
        while layer:
            smaller=set()
            for m in sorted(layer):
                if m in seen: continue
                seen.add(m)
                if any(np.any((orbit(m)&k)==orbit(m)) for k in accepted): continue
                num,value=symmetric_optimize(m,hall=with_hall); result[m]=value
                print(m, m.bit_count(),num,value,flush=True)
                if value is not None and value>1e-8: accepted.append(m);continue
                for i in range(15):
                    if m&(1<<i): smaller.add(int(min(orbit(m^(1<<i)))))
            layer=smaller
        for m in accepted: print('MAX',m,description(m),flush=True)
        raise SystemExit
    for arg in sys.argv[1:]:
        m=int(arg)
        print(m,description(m),optimize(m),flush=True)
