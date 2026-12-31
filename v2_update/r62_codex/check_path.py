from pathlib import Path
from replay import reject,capacity,replay
from collections import Counter
from inspect_tree import require
import sys
seed='ABCCBADABCCBADABCCBAEABCCBADABCCBAEABCCBAEABCCBAEABCCBADABCC'

def constrained(k,D,H,prefix):
    w=tuple(ord(x)-65 for x in prefix)
    result=bytearray()
    B=capacity(k)
    for t,c in enumerate(w):
        require(t<H and 0<=c<=min(k-1,max(w[:t],default=-1)+1),'name')
        require(all(w[i]!=c or w[t-1-i]!=c for i in range(t//2)),'invalid seed')
        tag=reject(w[:t+1],k,D,B)
        result.append(tag)
        if tag:
            return Counter(nodes=t+1,depth=t),result
    report,sub=replay(k,D,H,w,100000)
    result.extend(sub)
    report['nodes']+=len(w)
    return report,result
if __name__=='__main__':
    r,z=constrained(6,6,80,seed[:int(sys.argv[1])])
    print(r,len(z),flush=True)
    Path('build/python.trace').write_bytes(z)
