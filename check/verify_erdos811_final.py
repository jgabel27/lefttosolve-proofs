"""Replay the finite graphon support reductions for the proposed C6 proof."""
import json
import sys
from itertools import combinations
from erdos811_support_sat import analyze, root, new_allowed, orbit, words, edges
from erdos811_triples import exact_pairs
from erdos811_mixed_rows import mixed_examples
from erdos811_pair_supports import representatives,perm_edges
from erdos811_orientation import minimal_orientations,cell_set
from erdos811_three_marginals import symmetric_optimize,neighbors

early=(2012,5905,760,684)
middle=(662,684,920,1884,5905)
late=(662,684,920,1880,632)
last=(662,684,920,1880)

def caps(ms):
    caps={0}
    for m in ms:
        for y in set(map(int,orbit(m))):
            s=y
            while s:caps.add(s);s=(s-1)&y
    return caps

def half(m,same):
    return next(set(c) for c in combinations(range(6),3) if all(((i in c)==(j in c))==same for e,(i,j) in enumerate(edges) if m&(1<<e)))

def prelim():
    stages=[(4060,5905,760,684),early,middle,late,last]
    changes=[{m for m in representatives() if m in caps1-caps2} for caps1,caps2 in zip(map(caps,stages),map(caps,stages[1:]))]
    assert changes==[{4060},{122,238,617,760,954,2012},{45,110,121,659,693,922,1884,5905},{632}],changes
    path=root/'erdos811-prelim-duals.jsonl'
    data={(m,o,tuple(map(tuple,r))):c for m,o,r,c in map(json.loads,path.read_text().splitlines())}
    for m in (2012,954,1884,659,693,922,238,110,121,45,122,617,760):
        obj='diagonal' if m in (2012,954,1884,659,693,922) else 'support'
        opts=[()] if m not in (45,122,617,760) else [tuple(cell_set(x)) for x in minimal_orientations(m)]
        for req in opts:assert symmetric_optimize(m,obj,required=req,certificate=data[m,obj,req],hall=True),(m,req)
        print('exact pair dual',m,len(opts),flush=True)
    for m in (2012,954,659,693,922):
        n,found=mixed_examples(m,half(m,False),caps=early,exact=True)
        assert not found,(m,found)
        print('no mixed third row',m,n,flush=True)

def rootfiles(m):
    return [json.loads(s) for s in (root/f'erdos811-tripleroot-{m}.jsonl').read_text().splitlines()]

def triples(m):
    c=middle if m in (1884,5905) else late
    same=m in (5905,632)
    previous=rootfiles(m)
    retain=[]
    for j,entry in enumerate(exact_pairs(m,half(m,same),same,c,exact=True)):
        assert list(entry[:2])==previous[j][:2] and [list(q) for q in entry[2]]==previous[j][2]
        result=analyze(m,entry,budget=10000)
        assert result[0]!='limit',(m,j,result)
        if result[0]=='survives':retain.append(j)
    # Compare the entire enumeration, including an empty list.
    assert (j+1 if 'j' in locals() else 0)==len(previous)
    expected={656:[0,4,5,9,10,16],920:[1,5,13,14,16]}.get(m,[])
    assert set(retain)<=set(expected),(m,retain)
    print('exact rooted enumeration and extension check',m,len(previous),retain,flush=True)

def diag(m):
    group=[p for p,x in zip(words,orbit(m)) if x==m];rest=set(range(6))
    while rest:
        d=min(rest);rest-={p[d] for p in group}
        k=next(i for i in range(6) if i not in neighbors(m)[d])
        if (m,d)==(662,0):k=1
        req=[(d,d,k)];count=0
        for e in exact_pairs(m,None,None,late,required_points=req,low_trace=True,exact=True):
            r=analyze(m,e,budget=10000,need_mixed=False,extra=req,low_trace=True)
            assert r[0]=='excluded',(m,d,k,e[:2],r)
            count+=1
        print('exact positive-diagonal exclusion',m,d,k,count,flush=True)

def final():
    masks=caps(last);assert caps(late)-masks==set(map(int,orbit(632)))
    der=[int(g) for w,g in zip(words,perm_edges) if all(i!=k for i,k in enumerate(w))]
    relevant=[m for m in representatives() if m in masks and any(g&m==g for g in der)]
    assert relevant==[656,657,662,692,920,1880],relevant
    for m in (657,662,692):
        pieces=[g for g in der if g&m==g]
        assert len(pieces)==1 and pieces[0]!=m
    records=((656,(0,4,5,9,10,16)),(920,(1,5,13,14,16)),(1880,()))
    for step in range(4):
        remaining=[]
        for m,ids in records:
            rows=rootfiles(m);keep=[]
            for i in ids:
                ans=analyze(m,rows[i],cap_set=masks,records=records)
                assert ans[0]!='limit'
                if ans[0]=='survives':keep.append(i)
            remaining.append((m,tuple(keep)))
        records=tuple(remaining);print('exact recursive extension',step,records,flush=True)
        if not any(s for _,s in records):return
    raise ValueError(records)

if __name__=='__main__':
    if sys.argv[1]=='prelim':prelim()
    elif sys.argv[1]=='final':final()
    elif sys.argv[1]=='triples':
        for s in sys.argv[2:]:triples(int(s))
    elif sys.argv[1]=='diagonal':
        for s in sys.argv[2:]:diag(int(s))
