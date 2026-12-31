"""Independent breadth-first expansion, then serialize in depth-first order."""
from concurrent.futures import ProcessPoolExecutor
import os
from replay import reject,capacity
from inspect_tree import require

def job(arg):
    word,k,D=arg
    return reject(word,k,D,capacity(k))

def grow(k,D,H,prefix):
    stem=tuple(ord(c)-65 for c in prefix)
    active=[()]
    children={}
    outcome={}
    peak=0
    with ProcessPoolExecutor(max_workers=int(os.environ['JOBS'])) as pool:
        for n in range(H):
            if not active:
                break
            work=[]
            for w in active:
                forbidden={w[j] for j in range(n//2) if w[j]==w[-1-j]}
                colors=range(min(k,max(w,default=-1)+2))
                candidates=[w+(c,) for c in colors if c not in forbidden and (n>=len(stem) or c==stem[n])]
                if n<len(stem):
                    require(len(candidates)==1,'illegal restriction')
                work.extend(candidates)
                children[w]=candidates
            peak=max(peak,max((p[-1]+1 for p in work),default=0))
            results=pool.map(job,((w,k,D) for w in work),chunksize=max(1,len(work)//50))
            active=[]
            for w,r in zip(work,results,strict=True):
                outcome[w]=r
                if r==0:
                    active.append(w)
        require(not active,'live horizon')
    data=bytearray()
    def visit(w):
        for child in children[w]:
            data.append(outcome[child])
            if outcome[child]==0:
                visit(child)
    visit(())
    require(len(data)==len(outcome),'BFS accounting')
    return dict(nodes=len(children),depth=max(map(len,children)),attempted=peak),data
