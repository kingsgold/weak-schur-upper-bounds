"""Finite end tests for the two-ordinary-colour, weak-output width-13 case.

Inputs are the integer rays from weak_bound.py. Each stage is necessary, not
sufficient. Bits 1,2 are ordinary colours, 4 the special symbol. No SAT solver.
"""
from itertools import combinations, product
from shift_bound import pairset, require
from weak_bound import scan

Q = 13
X = 4
LETTERS = (1,2,X)


def columns(A,B,f,high):
    """Return ordinary options and the only possible special displacement.
    At the bottom compare differences of bulk cells; at the top compare sums.
    """
    sign = 1 if high else -1
    excluded = [pairset(S,sign,Q) for S in (A,B)]
    ans = {}
    for r in range(Q):
        mask = sum(c for c,D in zip((1,2),excluded) if r not in D)
        values = {f[x]+sign*f[y] for x,y in product(f,repeat=2) if (x+sign*y)%Q==r}
        require(values)  # otherwise the displacement would not be constrained
        ans[r] = mask, next(iter(values)) if len(values)==1 else None
    return ans


def scaled_walk(A,B,f):
    """Read the bottom along d,2d,..., where d is the least positive scale
    modulo 13. Here f describes the lifts divided by the actual positive scale,
    and A,B are also expressed in these new coordinates.
    """
    low = columns(A,B,f,False)
    bulk = tuple(1 if j in A else 2 if j in B else X for j in range(1,Q+1))
    choices = []
    first_options = []
    for j in range(1,Q+1):
        mask,v = low[j%Q]
        options = [c for c in (1,2) if mask&c]
        choices.append(options+([X] if v is not None else []))
        first_options.append(options+([X] if v is not None and v<=0 else []))
    # Forbidden common symbols for the two source columns and their sum.
    ban = {}
    for i,j in product(range(1,Q+1),repeat=2):
        a,b,c = [low[t%Q][1] for t in (i,j,i+j)]
        ban[i,j] = 7 if None not in (a,b,c) and a+b!=c else 3

    def children(first,prev,initial):
        def grow(word):
            z = len(word)-Q+1
            if z>Q:
                yield word[Q:]
                return
            for c in choices[z-1]:
                for x in range(1,Q+1):
                    y = Q+z-x
                    # In the transition out of the first row only, it can
                    # happen that the two summands are the same integer.
                    if initial and x==y:
                        continue
                    if first[x-1]==word[y-1]==c and ban[x,(y-1)%Q+1]&c:
                        break
                else:
                    yield from grow(word+(c,))
        return grow(prev)

    for first in product(*first_options):
        if any(first[x-1]==first[y-1]==first[x+y-1] and ban[x,y]&first[x-1]
               for x in range(1,Q) for y in range(x+1,Q+1-x)):
            continue
        seen = set(children(first,first,True))
        todo = list(seen)
        while todo:
            prev = todo.pop()
            if prev==bulk:
                return True
            for row in children(first,prev,False):
                if row not in seen:
                    todo.append(row)
                    seen.add(row)
    return False


def satisfiable(dom, rules):
    """Exhaustive 3-symbol search. A rule (triple,bit) forbids that common bit."""
    incident = [[] for _ in dom]
    for edge,bit in rules:
        for i in edge:
            incident[i].append((edge,bit))

    def search(d,stack):
        while stack:
            i = stack.pop()
            for cells,c in incident[i]:
                if d[i]!=c:
                    continue
                if any(not d[x]&c for x in cells):
                    continue
                free = [x for x in cells if d[x]!=c]
                if not free:
                    return False
                if len(free)==1:
                    x, = free
                    d[x] ^= c
                    if d[x] in LETTERS:
                        stack.append(x)
        left = [i for i,m in enumerate(d) if m not in LETTERS]
        if not left:
            return True
        j = max(left,key=lambda i:(-d[i].bit_count(),len(incident[i])))
        return any(search(d[:j]+[c]+d[j+1:],[j]) for c in (X,1,2) if d[j]&c)
    return search(dom,[i for i,m in enumerate(dom) if m in LETTERS])


def boundary(A,B,f,tail,height):
    """Test [1,height] and [13p+tail-height+1,13p+tail]. Here f uses the
    least possible positive scale. The represented cells are disjoint.
    """
    require(tail<Q)
    keys = [(0,x) for x in range(1,height+1)] + [(1,x) for x in range(tail-height+1,tail+1)]
    index = {k:j for j,k in enumerate(keys)}
    options = [columns(A,B,f,h) for h in (0,1)]
    dom = []
    disp = []
    for h,x in keys:
        mask,v = options[h][x%Q]
        if v is not None and (v>=x if h else v<x):
            mask |= X
        if not mask:
            return False
        dom.append(mask)
        disp.append(v)
    rules = []
    for i,j in combinations(range(len(keys)),2):
        h,x = keys[i]
        g,y = keys[j]
        k = index.get((h+g,x+y))
        if k is None:
            continue
        for c in LETTERS:
            if dom[i]&dom[j]&dom[k]&c:
                if c!=X or disp[i]+disp[j]!=disp[k]:
                    rules.append(((i,j,k),c))
    return satisfiable(dom,rules)


def scale(A,B,f,d):
    return ({x*d%Q for x in A}, {x*d%Q for x in B}, {x*d%Q:v*d for x,v in f.items()})


def main():
    rays = scan(Q)
    cases = []
    for T,A,B,w in rays:
        for sign in (1,-1):
            # The change of coordinates is unique on the nonzero residues.
            v = [sign*i for i in w]
            units = [u for u in range(1,Q) if all((u*x-y)%Q==0 for x,y in zip(T,v))]
            require(len(units)==1)
            u, = units
            P = {x*u%Q for x in A}
            R = {x*u%Q for x in B}
            f = {y%Q:y for y in v}
            if scaled_walk(P,R,f):
                # For d >= 53, every nonzero v_unit has |d * v_unit| >= 53 > max(|-43|, 52),
                # so v >= x and v < x stabilize and depend only on d mod 13.
                cases.extend(scale(P,R,f,d) for d in range(1,5*Q+1) if d%Q!=0)
    print('Signed rays:',2*len(rays),'; surviving the scaled walk:',len(cases)//(5*(Q-1)))
    require(any(boundary(*case,8,52) for case in cases))
    print('Control: tail 8 passes the necessary tests.')
    for height in (13,26,39,52):
        cases = [case for case in cases if boundary(*case,9,height)]
        print(f'width=13, tail=9, depth={height}: remaining={len(cases)}')
    require(not cases)


if __name__=='__main__':
    main()
