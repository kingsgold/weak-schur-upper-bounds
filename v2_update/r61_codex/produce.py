"""Produce C++ DFS trees in the round directory, replacing only complete traces."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os, subprocess, json
from itertools import combinations_with_replacement

def run_case(key):
    env={k:v for k,v in os.environ.items() if k!='PIN'}
    env['TRACE']='1'
    job=subprocess.run(['build/tree',*map(str,key)],text=True,capture_output=True,
                       env=env,timeout=600)
    lines=job.stdout.splitlines()
    if job.returncode!=0 or job.stderr or not lines or not lines[-1].endswith(' excluded'):
        raise RuntimeError((key,job.returncode,job.stderr[:150],lines[-1:]))
    receipt=lines.pop()
    print(receipt,flush=True)
    return dict(receipt=receipt,attempts=lines)


def run():
    from plan import PLANS
    import re
    pending=Path('runs/trace.pending')
    with ThreadPoolExecutor(min(16,len(os.sched_getaffinity(0)))) as pool, pending.open('w') as f:
        todo=[]
        for k,d,cap,omit,split in PLANS:
            for a in range(d+1):
                for b in range(d+1-a):
                    if (a,b) in omit:
                        continue
                    core=(k,d,60,16,cap,a,b)
                    m=d-a-b if (a,b) in split else 0
                    if k==62:
                        todo.append((core,(),m))
                    else:
                        for rv in combinations_with_replacement(range(2,k),m):
                            todo.append((core,rv,0))
        while todo:
            keys=[(*core,*pref,*([61]*m)) for core,pref,m in todo]
            new=[]
            for (core,pref,m),row in zip(todo,pool.map(run_case,keys),strict=True):
                print(json.dumps(row,separators=(',',':')),file=f)
                if m:
                    peak=int(re.search('peak=([0-9]+)',row['receipt'])[1])
                    for i in range(pref[-1] if pref else 2,peak):
                        new.append((core,pref+(i,),m-1))
            todo=new
    pending.replace(Path('runs/trace.jsonl'))

if __name__=='__main__':
    run()
