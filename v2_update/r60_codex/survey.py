"""Bounded diagnostics for the five unresolved unrestricted profiles."""
from concurrent.futures import ThreadPoolExecutor
import subprocess as sp

def probe(args):
    q=[62,5,60,16,6000,*args]
    p=sp.run(['build/tree',*map(str,q)],text=True,capture_output=True,timeout=150)
    if p.returncode not in (0,1,3) or p.stderr:
        raise RuntimeError((p.returncode,p.stderr[:200]))
    return p.stdout.splitlines()[-1]

def cases():
    for a,b in [(1,3),(2,2),(3,1),(4,0)]:
        for i in (61,2,3,4,5):
            yield (a,b,i)
    for i in (61,2,3,4,5):
        yield (3,0,i,61)

if __name__=='__main__':
    with ThreadPoolExecutor(15) as pool:
        for receipt in pool.map(probe,cases()):
            print(receipt,flush=True)
