import json
from pathlib import Path
from erdos811_three_marginals import orbit, representatives, symmetric_optimize

root=Path(__file__).resolve().parent
def relabel(masks):return {int(y) for m in masks for y in orbit(m)}
def below(m,caps):return any(m&c==m for c in caps)

def check():
    initial=relabel([15871]); loose=relabel([5907,684,4060]); final=relabel([760,5905,684,4060])
    reps=set(representatives())
    first={m for m in reps if below(m,initial) and not below(m,loose)}
    second={m for m in reps if below(m,loose) and not below(m,final)}
    assert len(first)==110 and second=={633,5907}
    ds={}
    for name in ('erdos811-exact-supports.jsonl','erdos811-extra-supports.jsonl'):
        ds.update(json.loads(line) for line in (root/name).read_text().splitlines())
    assert set(ds)==first
    for m in sorted(first):assert symmetric_optimize(m,certificate=ds[m]),m
    for m,name in ((633,'633'),(5907,'bridge')):
        cert=json.loads((root/f'erdos811-{name}-dual.json').read_text())
        assert symmetric_optimize(m,certificate=cert,hall=True),m
    print('Checked all 112 shape exclusions and all 156 unlabeled graphs.',flush=True)
    cert=json.loads((root/'erdos811-cross-dual.json').read_text())
    assert symmetric_optimize(4060,'diagonal',certificate=cert)
    print('Checked the diagonal exclusion for the full three-by-three bipartite pattern.')

if __name__=='__main__':check()
