"""Weak-output fibre obstruction, two ordinary colours. Exact rational arithmetic."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd,lcm
from shift_bound import sumfree_sets,pairset,orbit,require


def candidates(q):
    full=frozenset(range(q))
    # disjoint sets, |T|<=9, A+B uniquely represented, so |A||B|<=q.
    sets=[(S,pairset(S,-1,q)-{0}) for S in sumfree_sets(q) if len(S)+q//2>=q-9]
    seen=set()
    for (A,X),(B,Y) in combinations(sets,2):
        if len(A)+len(B)<q-9 or len(A)*len(B)>q or X&Y or not A.isdisjoint(B):continue
        T=full-A-B
        # T cannot include an entire nonzero cyclic subgroup.
        if any(all(y in T for y in range(0,q,gcd(q,x))) for x in T if x):continue
        rep=orbit(q,T,A,B)
        if rep not in seen:
            seen.add(rep)
            yield rep


def triangle_test(q,T,A,B):
    D=[pairset(S,-1,q) for S in (A,B)]
    def edge(x,y):
        # Edges of displacement d in T all have length |f(d)|. Otherwise
        # we conservatively allow each edge to be coloured on its own.
        d=y-x
        return ('star',min(d,q-d)) if d in T or q-d in T else (x,y)
    lists={}
    for x,y in combinations(T,2):
        lists.setdefault(edge(x,y),{0,1}).intersection_update(
            i for i in (0,1) if y-x not in D[i])
    triangles=[{edge(x,y),edge(y,z),edge(x,z)} for x,y,z in combinations(T,3)
               if not any((x+y+z-3*t)%q==0 for t in (x,y,z))]
    changed=True
    while changed:
        changed=False
        for E in triangles:
            for i in E:
                for c in list(lists[i]):
                    if all(lists[j]=={c} for j in E if j!=i):
                        lists[i].remove(c)
                        changed=True
    return all(lists.values())


def generator(q,T):
    # Exact row reduction of f(x)+f(y)=f(z) on T, then back substitution.
    piv={}
    for x,y in combinations_with_replacement(T,2):
        z=(x+y)%q
        if z not in T:continue
        row=[Fraction((i==x)+(i==y)-(i==z)) for i in T]
        while True:
            j=next((i for i,a in enumerate(row) if a),None)
            if j is None:break
            a=row[j]
            if j not in piv:
                piv[j]=[s/a for s in row]
                break
            row=[s-a*t for s,t in zip(row,piv[j])]
    n=len(T)
    if len(piv)==n:
        return None   # full rank would force every lift to be zero
    # Stop, rather than discard any case, if the nullity is larger than one.
    require(len(piv)==n-1)
    v=[Fraction(1)]*n
    for j in sorted(piv,reverse=True):
        v[j]=-sum((v[i]*piv[j][i] for i in range(j+1,n)),Fraction(0))
    den=lcm(*(x.denominator for x in v))
    w=tuple(int(x*den) for x in v)
    if len(set(w))!=n:return None
    require(gcd(*w)==1)
    f=dict(zip(T,w))
    require(all(f[x]+f[y]==f[(x+y)%q] for x,y in product(T,T) if (x+y)%q in f))
    return w


def distances(q,T,A,B,v):
    D=[pairset(S,-1,q) for S in (A,B)]
    diff={}
    for i,j in combinations(range(len(T)),2):
        d=abs(v[i]-v[j])
        diff.setdefault(d,{0,1}).intersection_update(c for c in (0,1) if (T[i]-T[j])%q not in D[c])
    order=sorted(diff)
    for vals in product(*(diff[d] for d in order)):
        colors=dict(zip(order,vals))
        if not any(colors.get(x+y)==colors[x]==colors[y] for x,y in combinations(order,2)):
            return True
    return False


def scan(q):
    count=[0]*4;out=[]
    for T,A,B in candidates(q):
        count[0]+=1
        if not triangle_test(q,T,A,B):continue
        count[1]+=1
        f=generator(q,T)
        if f is None:continue
        count[2]+=1
        if not distances(q,T,A,B,f):continue
        count[3]+=1;out.append((T,A,B,f))
    print('q',q,'orbits, triangle, lifts, differences',count,flush=True)
    return out


if __name__=='__main__':
    for q in range(13,23):
        ports=scan(q)
        require(len(ports)==(10 if q==13 else 0))
