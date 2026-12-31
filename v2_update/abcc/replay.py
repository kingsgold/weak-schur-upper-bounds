"""Independent integer verifier. A word is a tuple of zero-based colors."""
from functools import lru_cache
from collections import Counter
import sys

def capacity(k):
    b = [2]
    for f in range(1,k+1):
        b.append(f*b[-1]+2)
    return b

@lru_cache(maxsize=262144)
def independence(mask, forbidden):
    if not mask:
        return 0
    i = mask.bit_length()-1
    rest = mask ^ (1<<i)
    nbr = 0
    for d in range(1,i+1):
        if forbidden & (1<<d):
            nbr |= 1<<(i-d)
    return max(independence(rest,forbidden),1+independence(rest & ~nbr,forbidden))

def alpha(f,len_):
    if len_ > 16:
        return len_
    mask = (1<<len_)-1
    return independence(mask,f & mask)

def pack(a, low, slack, charges, rows):
    # Literal offsets and sets of occupied cells. No bit masks for tail placement.
    horizon = min(16,len(a)-1)
    colors = range(len(low))
    calls = 0
    def place(filled):
        nonlocal calls
        calls += 1
        if calls>160:
            return True
        def moves(i, options):
            nonlocal slack
            if slack:
                low[i] += 1
                slack -= 1
                works = place(filled)
                low[i] -= 1
                slack += 1
                if works:
                    return True
            for witness in options:
                copy = filled.copy()
                for u,c in witness:
                    if u in copy:
                        if copy[u]!=c:
                            break
                    elif any(b==c and a[abs(u-v)]==c for v,b in copy.items()):
                        break
                    else:
                        copy[u]=c
                else:
                    if copy!=filled and place(copy):
                        return True
            return False
        for s in range(1,horizon+1):
            for i in colors:
                if charges[i][s] > low[i]+sum(u<s and j==i for u,j in filled.items()):
                    return moves(i, [((u,i),) for u in range(s)])
        for r,out,base,dem in rows:
            i = a[r]
            count = sum(u<r and j==i for u,j in filled.items()) if out else 0
            debit = {}
            for t,delta in dem:
                x,y=a[t],a[t+r]
                b=x if out else y
                pairs=sum(filled.get(u)==x and filled.get(u+r)==y for u in range(t))
                if delta-pairs>debit.get(b,(0,))[0]:
                    debit[b]=(delta-pairs,t)
            if base + sum(x for x,t in debit.values()) > low[i]+count:
                opts=[((u,i),) for u in range(r)] if out else []
                for b,(_,t) in sorted(debit.items()):
                    opts.extend(((u,a[t]),(u+r,a[t+r])) for u in range(t))
                return moves(i,opts)
        return True
    return place({})

def reject(word,k,D,B):
    n = len(word)
    a = (-1,)+word
    q = max(word)+1
    loc = [[] for c in range(q)]
    for j,c in enumerate(word,1):
        loc[c].append(j)
    pos = [sum(1<<v for v in s) for s in loc]
    forbidden = [{u+v for h,v in enumerate(s) for u in s[:h]} for s in loc]
    def can(u,c):
        return a[u]==c if u<=n else u>126 or u not in forbidden[c]

    # The set of candidate pivots always lies inside [1,n]. Pass it explicitly
    # through partitions, using absolute distances on both sides of each pivot.
    def lower(P, pivots):
        mx=max(p for p,_ in P)
        right = [s for s in pivots if s>mx]
        best=0
        for h,s in enumerate(right[:3],1):
            best=max(best,split(P,pivots,s,mx)-h)
        for s in pivots:
            if s<mx:
                best=max(best,split(P,pivots,s,mx))
        return best

    def split(P,pivots,s,mx):
        left=False
        right=0
        for p,c in P:
            y = max(s,p)+abs(s-p)
            if y>max(mx,s) and can(y-s,c) and all(can(y-i,b) for i,b in P):
                if p<s:
                    left=True
                else:
                    right+=1
        val = 2-left-right
        if len(P)<k:
            buckets = {}
            for w in pivots:
                if w!=s:
                    b=a[abs(w-s)]
                    if all(b!=color for _,color in P):
                        buckets.setdefault(b,[]).append(w)
            for b,group in buckets.items():
                val+=lower(P+((s,b),),group)
        return val

    low = [0]*q
    charges = [[0]*(n+1) for i in range(q)]
    small = []
    for r in range(1,n+1):
        i=a[r]
        for out in (False,True):
            base=1+int(not can(2*r,i))-(0 if out else sum(v<=r for v in loc[i]))
            bumps=[]
            for b in range(q):
                if b==i:
                    continue
                x,y=(b,i) if out else (i,b)
                pivots=[v for v in loc[x] if a[abs(v-r)]==y]
                cost=lower(((0,x),(r,y)),pivots) if pivots else 0
                extra=[]
                for t in loc[x]:
                    if t+r>n or a[t+r]!=y:
                        continue
                    shifted = [z for z in range(1,n+1) if a[abs(z-t)]==x and a[abs(z-t-r)]==y]
                    value=split(((t,x),(r+t,y)),shifted,0,r+t)
                    cost=max(cost,value-alpha(pos[x]|pos[y],t))
                    extra.append((t,value))
                base+=cost
                bumps.extend((t,b,val-cost) for t,val in extra if val>cost)
            bumps.sort()
            if r<=16:
                small.append((r,out,base,[(t,v) for t,b,v in bumps if r+t<=16]))
            if out:
                charges[i][r]=max(charges[i][r],base)
            d=base-(alpha(pos[i],r) if out else 0)
            used=[0]*q
            for t,b,v in bumps:
                used[b]=max(used[b],v)
                s=t+r if out else t
                target=base+sum(used)
                charges[i][s]=max(charges[i][s],target)
                d=max(d,target-alpha(pos[i],s))
            low[i]=max(low[i],d)
            if sum(low)>D:
                return 2
    for s in range(1,n+1):
        if sum(max(low[i],max(charges[i][:s+1])) for i in range(q))>D+s:
            return 3
    return 0 if pack(a,low,D-sum(low),charges,small) else 4

def replay(k,D,H,prefix=(),cap=None):
    B=capacity(k)
    tally=Counter()
    trace=bytearray()
    def dfs(w):
        n=len(w)
        tally['nodes']+=1
        tally['depth']=max(tally['depth'],n)
        if n==H or (cap and tally['nodes']>cap):
            raise ValueError('open branch '+''.join(chr(65+i) for i in w))
        deny={w[i] for i in range(n//2) if w[i]==w[n-1-i]}
        for c in range(min(k,max(w,default=-1)+2)):
            if c in deny:
                continue
            child=w+(c,)
            reason=reject(child,k,D,B)
            trace.append(reason)
            tally[reason]+=1
            if reason==0:
                dfs(child)
    dfs(prefix)
    return tally,trace

if __name__=='__main__':
    k,D,H,cap=map(int,sys.argv[1:5])
    report,path=replay(k,D,H,cap=cap)
    print(report,len(path))
