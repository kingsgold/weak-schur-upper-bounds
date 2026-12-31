"""Conditioned trees: depth-first producer and breadth-first verifier."""
import json,subprocess
from pathlib import Path
from inspect_tree import walk,require,fault_cases,Invalid
from breadth import grow
from test_small import small

K,H=11,80
LENGTH=4

def command(cmd,expected=0,limit=600):
    p=subprocess.run(cmd,capture_output=True,text=True,timeout=limit)
    require(p.returncode==expected,'unexpected exit '+str(p.returncode)+' '+p.stdout[:200]+p.stderr[:500])
    return p.stdout

def trees(prefix,D):
    print('Start D=',D,flush=True)
    target='build/cold.tree'
    base=['build/tree',str(K),str(D),str(H),'0',target,prefix]
    log=command(base)
    require(' excluded tags ' in log,'pending tree')
    a=Path(target).read_bytes()
    tally,b=grow(K,D,H,prefix)
    if a!=b:
        idx=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
        raise Invalid('first disagreement '+str((idx,a[idx:idx+4],b[idx:idx+4])))
    cold=walk(a,b,K,D,H,prefix)
    require(cold['nodes']==tally['nodes'] and cold['depth']==tally['depth'],'python statistics')
    expected=f"{K} D={D} H={H} nodes={cold['nodes']} edges={cold['edges']} depth={cold['depth']} excluded tags "+' '.join(map(str,cold['tags']))
    require(log.strip()==expected,'C++ statistics')
    require(cold['depth']>=len(prefix) and cold['edges']>len(prefix),'nonempty branching')
    negatives=fault_cases(a,K,D,H,prefix)
    short=base.copy()
    short[3]=str(len(prefix))
    require('survivor' in command(short,2),'horizon must stay open')
    negatives['early_stop']='survivor'
    cap=base.copy()
    cap[4]='1'
    require('limit' in command(cap,3),'node limit must stay open')
    negatives['budget_stop']='limit'
    try:
        walk(a,b,K,D,H,'')
    except Invalid as e:
        negatives['remove_condition']=str(e)
    else:
        raise Invalid('unconditional interpretation')
    Path(f'runs/d{D}_cpp.trace').write_bytes(a)
    Path(f'runs/d{D}_python.trace').write_bytes(b)
    Path(f'runs/d{D}_tree.log').write_text(log)
    require(cold['peak']<K and tally['attempted']<=K,'insufficient width')
    require(prefix=='ABCC' and D in (6,7) and H==80 and K==11,'unexpected parameters')
    cold.pop('N')
    cold['width']=cold.pop('k')
    cold['largest_rank_tried']=tally['attempted']
    cold['min_k']=5
    cold['min_N']=5*130-D
    require(cold['min_N']>2*H,'head-tail separation')
    return dict(tree=cold,negative_controls=negatives,dual_replay=True)


if __name__=='__main__':
    x=small()
    require(sum(r['prefixes'] for r in x)==15,'small prefix total')
    results=[trees('ABCC',d) for d in (6,7)]
    print('SUMMARY',json.dumps(dict(examples=x,results=results),sort_keys=True))
