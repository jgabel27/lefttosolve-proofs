"""Run the finite checks in the order used by the paper. Use regular Python, without -O."""
from pathlib import Path
from subprocess import run
import sys

from erdos811_support_sat import analyze, bit, closure, pairs

def controls():
    # Addition modulo six has an actual parity cut. Removing the assumption
    # of no cut must permit the following four known examples.
    caps=closure((4060,5905,760,684))
    for roots in ((0,1,3),(0,2,4),(0,3,5),(0,0,0)):
        points=[tuple((a+z)%6 for a in roots) for z in range(6)]
        graphs=[sum(set(bit(q[a],q[b]) for q in points)) for a,b in pairs]
        result=analyze(graphs[0],(graphs[1],graphs[2],points,[]),need_mixed=False,
                       cap_set=caps,assume_no_cut=False)
        assert result[0]=='survives',(roots,result)
    print('Four additive parity-cut controls passed.',flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions must be enabled.')
    wd=Path(__file__).resolve().parent
    for args in [
        ['erdos811_pair_supports.py','--certificate'],
        ['verify_erdos811_caps.py'],
        ['verify_erdos811_final.py','prelim'],
        ['verify_erdos811_final.py','triples','1884','5905','632','1880','920','656'],
        ['verify_erdos811_final.py','diagonal','656','657','662','692','920','1880'],
        ['verify_erdos811_final.py','final']
    ]:
        run([sys.executable,*args],check=True,cwd=wd)
    controls()
    print('All finite checks passed.',flush=True)
