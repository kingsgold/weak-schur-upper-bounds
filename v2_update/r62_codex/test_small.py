"""Exhaust all restricted growth weak colorings at the two small sharp sizes."""
from replay import reject,capacity
from inspect_tree import require

def small():
    checks=[]
    for k,N in [(2,8),(3,23)]:
        b=capacity(k)
        D=k*b[-2]-N
        solutions=[]
        tested=set()
        def dfs(w):
            j=len(w)+1
            if j>N:
                solutions.append(w)
                return
            no={w[i-1] for i in range(1,(j+1)//2) if w[i-1]==w[j-i-1]}
            for x in range(min(k,max(w,default=-1)+2)):
                if x not in no:
                    dfs(w+(x,))
        dfs(())
        require(solutions,'small example')
        for w in solutions:
            for n in range(1,N//2+1):
                p=w[:n]
                if p not in tested:
                    require(reject(p,k,D,b)==0,'False positive on actual coloring '+str(p))
                    tested.add(p)
        checks.append(dict(k=k,N=N,D=D,colorings=len(solutions),prefixes=len(tested)))
    return checks
if __name__=='__main__':
    print(small())
