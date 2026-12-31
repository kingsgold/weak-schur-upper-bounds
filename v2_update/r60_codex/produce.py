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
    cases=[]
    for k,d,cap,omit in plans():
        for a in range(d+1):
            for b in range(d+1-a):
                if (a,b) not in omit:
                    extra = d-a-b if k==8 and (a,b) in {(3,0),(3,1),(4,0)} else 0
                    for reserved in combinations_with_replacement(range(2,k),extra):
                        cases.append((k,d,60,16,cap,a,b,*reserved))
    with ThreadPoolExecutor(min(12,len(os.sched_getaffinity(0)))) as pool:
        pending=Path('runs/trace.pending')
        with pending.open('w') as f:
            for row in pool.map(run_case,cases):
                print(json.dumps(row,separators=(',',':')),file=f)
        pending.replace(Path('runs/trace.jsonl'))

def plans():
    return [(5,6,50000,set()), (8,5,50000,set())]

if __name__=='__main__':
    run()
