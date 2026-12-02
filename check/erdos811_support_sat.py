import json
import sys
from itertools import combinations, product
from pathlib import Path
from functools import lru_cache
import numpy as np
import z3
from pysat.solvers import Solver
from erdos811_pair_supports import edges,edge_index,orbit,words

root=Path(__file__).resolve().parent
pairs=list(combinations(range(3),2))
def bit(i,j):
    return 0 if i==j else 1<<edge_index[tuple(sorted((i,j)))]
def bits(u):
    while u:
        yield (u&-u).bit_length()-1
        u&=u-1
def forbidden_masks(caps):
    return [u for u in range(32768) if u not in caps and all((u^(1<<i)) in caps for i in bits(u))]
def closure(caps):
    result={0}
    for cap in caps:
        for image in set(orbit(cap)):
            image=int(image);z=image
            while z:result.add(z);z=(z-1)&image
    return result
allowed=closure((662,684,920,1884,5905))
new_allowed=closure((662,684,920,1880,632))
old_forbidden=forbidden_masks(allowed);new_forbidden=forbidden_masks(new_allowed)

@lru_cache(None)
def rooted_options(graph,records):
    results={}
    for m,idxs in records:
        rows=[json.loads(s)[:2] for s in (root/f'erdos811-tripleroot-{m}.jsonl').read_text().splitlines()]
        for p,im in enumerate(orbit(m)):
            if im!=graph:continue
            h=frozenset(words[p][:3])
            if 0 not in h:h=frozenset(range(6))-h
            opts=results.setdefault(h,set())
            for j in idxs:
                u,v=rows[j];uu,vv=int(orbit(u)[p]),int(orbit(v)[p])
                opts.add((uu,vv));opts.add((vv,uu))
    return results

def analyze(m,entry,budget=10000,full=True,need_mixed=True,extra=(),required_pairs=(),cap_set=None,low_trace=False,records=(),assume_no_cut=True):
    u,v,pts,_=entry;pts=[tuple(q) for q in pts];graphs=(m,u,v);n=len(pts)
    outer=z3.SolverFor('QF_LRA');clauses=[]
    # Each outer positive root cell i is variable i+1. In the inner
    # system the six foot colors are separate positive-possibility bits.
    def base(i):return 1+i
    def foot(i,l):return n+1+6*i+l
    def link(a,b):return 7*n+1+15*a+b
    req=[]
    pos=[[i for i,q in enumerate(pts) if q[a]==k] for a in range(3) for k in range(6)]
    req.extend(pos)
    for (a,b),g in zip(pairs,graphs):
        for j in bits(g):req.append([i for i,q in enumerate(pts) if bit(q[a],q[b])==1<<j])
    if cap_set is None:cap_set=allowed if m in (1884,5905) else new_allowed
    forbidden=old_forbidden if cap_set is allowed else new_forbidden if cap_set is new_allowed else forbidden_masks(cap_set)
    if need_mixed:
        h=next(set(c) for c in combinations(range(6),3) if all(((i in c)==(j in c))==(m in (632,5905)) for b,(i,j) in enumerate(edges) if m&(1<<b)))
        req.extend([[i for i,q in enumerate(pts) if ((q[0] in h)==(q[2] in h))==s] for s in (False,True)])
    req.extend([[i for i,q in enumerate(pts) if q==p] for p in extra])
    req.extend([[i for i,q in enumerate(pts) if q[:2]==p] for p in required_pairs])
    masses=[z3.Real(f'm_{i}') for i in range(n)]
    switches=[mass>0 for mass in masses]
    outer.add(*(p>=0 for p in masses))
    for group in pos:outer.add(sum(masses[i] for i in group)==1)
    if low_trace:outer.add(sum(masses[i] for i,q in enumerate(pts) if q[0]==q[1])<1)
    for group in req:outer.add(z3.Or([switches[i] for i in group]))
    for i,q in enumerate(pts):
        clauses.append([-base(i)]+[foot(i,l) for l in range(6)])
        for l in range(6):
            clauses.append([-foot(i,l),base(i)])
            for a,k in enumerate(q):
                if k!=l:clauses.append([-foot(i,l),link(a,edge_index[tuple(sorted((k,l)))])])
    for a in range(3):
        for g in forbidden:clauses.append([-link(a,j) for j in bits(g)])
    for (a,b),g in zip(pairs,graphs):
        for i,e in enumerate(edges):
            for j,f in enumerate(edges):
                rem=set(range(6))-set(e)-set(f)
                if len(rem)==2 and bit(*rem)&g:clauses.append([-link(a,i),-link(b,j)])
    for t,s in combinations(range(n),2):
        g=0
        for x,y in zip(pts[t],pts[s]):g|=bit(x,y)
        for l,k in product(range(6),repeat=2):
            if (g|bit(l,k)) not in cap_set:clauses.append([-foot(t,l),-foot(s,k)])
    # Any actual fourth row can see all six colors. Forced root marginals
    # hold even when some additional, unassumed cells were switched on.
    for l in range(6):clauses.append([foot(i,l) for i in range(n)])
    for group in req:clauses.append([base(i) for i in group])
    # Encode Hall for each of the 3 pairings with the fourth coordinate.
    # An occupied pair must occur in a perfect matching. An absent
    # transition can be allowed by link; actual oriented support is a
    # separate variable, backed by at least one joint foot event.
    nxt=7*n+46
    for a in range(3):
        match=np.arange(nxt,nxt+36).reshape(6,6);nxt+=36
        for k,l in product(range(6),repeat=2):
            vs=[foot(i,l) for i,q in enumerate(pts) if q[a]==k]
            p=int(match[k,l]);clauses.append([-p]+vs)
            for s in vs:clauses.append([-s,p])
        for subset in range(1,63):
            L=list(bits(subset));r=len(L)
            # If the neighbors of L lie in T with |T|=|L|, all
            # transitions into T from the other side of L have zero mass.
            for T in combinations(range(6),r):
                safe=[int(match[k,l]) for k in L for l in range(6) if l not in T]
                for k in range(6):
                    if k not in L:
                        for l in T:clauses.append(safe+[-int(match[k,l])])
    mixing=[]
    status={}
    for a in range(3):
        for h in combinations(range(6),3):
            if 0 not in h:continue
            mixing.append(nxt);nxt+=1
            for same in (False,True):
                vs=[foot(i,l) for i,q in enumerate(pts) for l in range(6) if ((q[a] in h)==(l in h))==same]
                clauses.append([-mixing[-1]]+vs)
                if records:
                    status[a,frozenset(h),same]=nxt
                    for f in vs:clauses.append([-f,nxt])
                    nxt+=1
    if records:
        for (a,b),graph in zip(pairs,graphs):
            for h,opts in rooted_options(graph,records).items():
                choices=[]
                for uu,vv in opts:
                    sel=nxt;nxt+=1;choices.append(sel)
                    for r,g in ((a,uu),(b,vv)):
                        for j in bits(32767^g):clauses.append([-sel,-link(r,j)])
                diagonal=[base(i) for i,q in enumerate(pts) if q[a]==q[b]]
                clauses.append(diagonal+[-status[a,h,True],-status[a,h,False]]+choices)
    inner=Solver(name='cadical195',bootstrap_with=clauses)
    audit=Solver(name='glucose4',bootstrap_with=clauses)
    trials=0;solves=0
    def learn(clause):
        outer.add(z3.Or([switches[abs(b)-1] if b>0 else z3.Not(switches[abs(b)-1]) for b in clause]))
    while True:
        status=outer.check()
        if status==z3.unsat:return ('excluded',trials,solves)
        if status!=z3.sat:raise RuntimeError(outer.reason_unknown())
        trials+=1
        if trials>budget:return ('limit',trials,solves)
        model=outer.model();S=[i for i in range(n) if z3.is_true(model.eval(switches[i]))]
        ass=[base(i) for i in S]
        absent=[-base(i) for i in range(n) if i not in S]
        bad=False
        witnesses=([(v,None) for v in mixing] if assume_no_cut else [])+[(foot(i,l),i) for i in S for l in range(6)]
        for footvar,i in witnesses:
            solves+=1
            if inner.solve(assumptions=[footvar]+ass):
                if not full or inner.solve(assumptions=[footvar]+ass+absent):continue
            core=inner.get_core() or []
            if len(core)>3:
                # A smaller core excludes all other laws sharing
                # these same support decisions.
                for b in list(core):
                    if b not in core or b==footvar:continue
                    other=[z for z in core if z!=b]
                    if not inner.solve(assumptions=other):core=inner.get_core() or []
            if audit.solve(assumptions=core):
                raise AssertionError(('invalid UNSAT core',m,u,v,core))
            clause=[-v0 for v0 in core if v0!=footvar]
            if footvar in core and i is not None:clause.append(-base(i))
            learn(clause)
            bad=True;break
        if not bad:return ('survives',trials,solves,S)

if __name__=='__main__':
    m,start,end=map(int,sys.argv[1:4])
    lines=(root/f'erdos811-tripleroot-{m}.jsonl').read_text().splitlines()
    keep=set(map(int,sys.argv[5:]))
    for i,entry in enumerate(lines[start:end],start):
        if keep and i not in keep:continue
        print(i,analyze(m,json.loads(entry),int(sys.argv[4]) if len(sys.argv)>4 else 10000),flush=True)
