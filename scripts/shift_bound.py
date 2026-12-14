"""Reproduce the finite parts of the two-new-colour shifted template theorem.

No SAT solver, external data, shift bound, or bound on the number of nonperiodic
rows. See report.md for the reduction. All residues are zero-based; row words
are in column order 1,2,...,q (last column = residue 0).
"""
from itertools import combinations, product
from math import gcd


def require(condition):
    if not condition:
        raise ArithmeticError('failed a proof check')


def sumfree_sets(q):
    """Increasing enumeration in Z/qZ, keeping all sums and differences banned."""
    def grow(S, banned, start):
        yield S
        for x in range(start, q):
            if x in banned or 2*x % q in S:
                continue
            U = S | {x}
            new = {(x+y) % q for y in U} | {(x-y) % q for y in U} | {(y-x) % q for y in U}
            yield from grow(U, banned | new, x+1)
    yield from grow(frozenset(), {0}, 1)


def pairset(S, sign, q):
    return {(i+sign*j) % q for i in S for j in S}


def possible(T, A, B, q):
    """Test whether the difference lists on the complete graph on T admit
    a triangle-free two-edge-colouring. At most 10 edges.
    """
    D = [pairset(C, -1, q) for C in (A, B)]
    edges = []
    for u, v in combinations(sorted(T), 2):
        options = [c for c in (0, 1) if v-u not in D[c]]
        if not options:
            return False
        edges.append((len(options), u, v, options))
    edges.sort()
    adj = [{u:set() for u in T} for _ in (0, 1)]

    def extend(i):
        if i == len(edges):
            return True
        _, u, v, options = edges[i]
        for c in options:
            g = adj[c]
            if g[u].isdisjoint(g[v]):
                g[u].add(v)
                g[v].add(u)
                if extend(i+1):
                    return True
                g[u].remove(v)
                g[v].remove(u)
        return False
    return extend(0)


def orbit(q, T, A, B):
    """Classify the surviving partitions, NOT the entire boundary problem."""
    def scale(u, S):
        return tuple(sorted(u*x % q for x in S))
    return min((scale(u, T), scale(u, P), scale(u, Q))
               for u in range(1,q) if gcd(u,q)==1 for P,Q in ((A,B),(B,A)))


def middle_scan(q):
    # A nonempty sum-free set and its translate by any member are disjoint.
    candidates = [S for S in sumfree_sets(q) if len(S)+q//2 >= q-5]
    full = frozenset(range(q))
    tested = 0
    survivors = []
    for A, B in combinations(candidates, 2):
        if len(A)+len(B) < q-5 or not A.isdisjoint(B):
            continue
        # A=B would imply both empty and |T|>5, so we lose nothing.
        T = full-A-B
        tested += 1
        if possible(T, A, B, q):
            survivors.append(orbit(q, T, A, B))
    return tested, survivors


FIRST = ((0,1,3,4,8), (2,9), (5,6,7))
SECOND = ((0,1,3,4,9), (2,5,8), (6,7))
UNITS = (1,3,7,9)


def sub(x,y):
    return (x[0]-y[0], x[1]-y[1])


def reaches(unit, tail):
    """Necessary first-row test, then reachability of the bulk, ignoring
    all triples except those with one summand in the first row.
    """
    T, A, B = ({unit*x % 10 for x in S} for S in SECOND)
    bulk = ''.join('A' if j in A else 'B' if j in B else 'X' for j in range(1,11))
    D = [pairset(S, -1, 10) for S in (A,B)]
    forced = pairset(A, 1, 10) & pairset(B, 1, 10)
    require(forced <= T)
    # Formal lifts: 0, a, -a, b, a+b. A nonzero difference of forms which
    # is 0 mod 10 here cannot vanish over the integers (see the three cases).
    V = [(0,0), (1,0), (-1,0), (0,1), (1,1)]
    def residue(v):
        return unit*(v[0]+3*v[1]) % 10

    def formally_zero(v):
        require(residue(v)==0)
        if v == (0,0):
            return True
        # b=3a or a=-3b would force 1..5 times a common distance;
        # b=-2a is excluded by congruence.
        require(v in ((3,-1),(-3,1),(1,3),(-1,-3),(4,2),(-4,-2)))
        return False

    lift = {}
    choices = []
    for j in range(1,11):
        r = j % 10
        options = ''.join(c for c,diff in zip('AB',D) if r not in diff)
        forms = {sub(x,y) for x in V for y in V if residue(sub(x,y)) == r}
        require(forms)
        for v,w in combinations(forms,2):
            require(not formally_zero(sub(v,w)))
        if len(forms)==1:
            lift[j] = next(iter(forms))
            options += 'X'
        choices.append(options)

    # A and B may never make an all-equal triple. X may only do so if the
    # three lifts add. Look up the forbidden equal labels by columns.
    ban = {}
    for i,j in product(range(1,11),repeat=2):
        k = (i+j-1)%10+1
        ban[i,j] = 'AB'
        if i in lift and j in lift and k in lift:
            if not formally_zero(sub(sub(lift[k],lift[i]),lift[j])):
                ban[i,j] += 'X'

    def first_rows():
        for row in product(*choices):
            if any(row[t-1]=='X' for t in forced if 1<=t<=tail):
                continue
            # Position 10 is X with base index 1, not a sum of two indices.
            if any(row[i-1]==row[9-i]=='X' for i in range(1,6)):
                continue
            if any(row[i-1]==row[j-1]==row[i+j-1] in ban[i,j]
                   for i in range(1,6) for j in range(i,11-i)):
                continue
            yield ''.join(row)

    def children(first, prev):
        # To get column z of the next row by adding column x of the first
        # row, use position 10+z-x in prev+partial, already determined.
        def grow(partial):
            z = len(partial)+1
            if z==11:
                yield partial
                return
            joined = prev+partial
            for c in choices[z-1]:
                if all(first[x-1]!=c or joined[10+z-x-1]!=c or
                       c not in ban[x,(z-x-1)%10+1] for x in range(1,11)):
                    yield from grow(partial+c)
        yield from grow('')

    total = 0
    survivors = []
    for first in first_rows():
        total += 1
        seen = {first}
        stack = [first]
        while stack and bulk not in seen:
            for row in children(first,stack.pop()):
                if row not in seen:
                    seen.add(row)
                    stack.append(row)
        if bulk in seen:
            survivors.append(first)
    return total, survivors


def eliminate_first():
    """Verify FIRST = ({0,1,3,4,8}, {2,9}, {5,6,7}) is impossible by Z-additivity on T."""
    T, A, B = (set(s) for s in FIRST)
    # Every additive map f: T -> Z with f(0)=0 has f(4)=-2a, f(1)=-3a, f(8)=-4a (a = f(3) != 0):
    # (1+3=4, 4+4=8, 8+3=1 mod 10 => f(1)=f(4)-a, f(8)=2f(4), 2f(4)+a=f(4)-a => f(4)=-2a).
    # Positive distances |f(u)-f(v)| realize all multiples 1..5 of |a|, impossible since S(2) = 4.
    f = {0: 0, 3: 1, 4: -2, 1: -3, 8: -4}
    for u in T:
        for v in T:
            w = (u + v) % 10
            if w in T:
                require(f[u] + f[v] == f[w])
    dists = {abs(f[u] - f[v]) for u in T for v in T if u != v}
    require(dists == {1, 2, 3, 4, 5})
    for col in product((0, 1), repeat=5):
        if all(col[x - 1] != col[y - 1] or col[x - 1] != col[x + y - 1]
               for x in range(1, 6) for y in range(x, 6 - x)):
            raise AssertionError('unexpected strong 2-coloring of {1..5}')


def main():
    for q in range(10,26):
        tested, survivors = middle_scan(q)
        print(f'q={q}: pairs={tested}, passing={len(survivors)}, orbits={len(set(survivors))}')
        require(set(survivors)==({FIRST,SECOND} if q==10 else set()))
    eliminate_first()
    print('q=10 FIRST orbit: eliminated by Z-additivity on T (realizes {1..5} multiples).')
    for unit in UNITS:
        count, rows = reaches(unit,3)
        print(f'q=10, tail=3, unit={unit}: first rows={count}, reaching bulk={len(rows)}')
        require(not rows)
    count, rows = reaches(1,2)
    require('ABXXABBAXX' in rows)
    print('Control: the known tail-2 first row reaches the bulk.')


if __name__=='__main__':
    main()
