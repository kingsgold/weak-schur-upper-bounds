"""Diagnostic only. Survival and budget exhaustion are separate exit codes."""
from itertools import combinations_with_replacement
from concurrent.futures import ThreadPoolExecutor, as_completed
from subprocess import run
import sys
import os
def test(key):
    p=run(['build/tree',*map(str,key)],text=True,capture_output=True,timeout=420)
    if p.returncode not in [0,1,3] or p.stderr:
        raise RuntimeError((key,p.returncode,p.stderr[:120]))
    return p.stdout.splitlines()
def tasks():
    for k,d,cap in [(62,5,16000),(6,6,18000)]:
        for a in range(d+1):
            for b in range(d+1-a):
                yield k,d,60,16,cap,a,b
def deep():
    for a,b in [(3,1),(4,0),(3,0),(1,3),(2,2)]:
        for extra in combinations_with_replacement([2,3,4,5,61],5-a-b):
            yield (62,5,60,16,11000,a,b,*extra)
if __name__=='__main__':
    cases=tasks() if len(sys.argv)==1 else deep()
    with ThreadPoolExecutor(14) as pool:
        jobs={pool.submit(test,q):q for q in cases}
        for j in as_completed(jobs):
            info=j.result()
            print(info[-1],flush=True)
            if len(info)>1:
                print('path',''.join(chr(65+int(x)) for x in info[0].split()),flush=True)
