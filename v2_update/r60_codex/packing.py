"""Simultaneous lower quotas for single tail colours and ordered pairs."""
from functools import lru_cache
from itertools import combinations
from math import comb


def arrange(dom, quotas, length):
    # Precompute alternatives *per quota*, then add a whole set of occurrences.
    constraints=[]
    for (t,a,r,b), minimum in quotas.items():
        placements=[]
        for i in range(t):
            if dom[-i]&a and (not b or dom[-i-r]&b):
                placements.append(((i,a),(i+r,b)) if b else ((i,a),))
        if len(placements)<minimum:
            return False
        constraints.append((minimum,placements))
    constraints.sort(key=lambda item:comb(len(item[1]),item[0]))

    @lru_cache(maxsize=4096)
    def fit(index, fixed):
        if index==len(constraints):
            return True
        deficit,placements=constraints[index]
        free=[]
        for p in placements:
            if all(fixed[i]==a for i,a in p):
                deficit-=1
            elif all(fixed[i] in (0,a) for i,a in p):
                free.append(p)
        if deficit<=0:
            return fit(index+1,fixed)
        for subset in combinations(free,deficit):
            copy=list(fixed)
            good=True
            for atoms in subset:
                for x,a in atoms:
                    if copy[x]==a:
                        continue
                    if copy[x] or any(b==a and dom[abs(x-y)]==a for y,b in enumerate(copy)):
                        good=False
                        break
                    copy[x]=a
                if not good:
                    break
            if good and fit(index+1,tuple(copy)):
                return True
        return False

    start=tuple(dom[-i] if dom[-i].bit_count()==1 else 0 for i in range(length))
    result=fit(0,start)
    fit.cache_clear()
    return result
