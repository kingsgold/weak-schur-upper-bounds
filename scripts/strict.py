"""No equality in the k*B(k-1) weak Schur bound, k>=3.

Enumerate initial words up to renaming, with NO alphabet cap. The cone
calculation is redone from scratch on each word. No solver or input files.
See upper.md. Requires Python >= 3.10.
"""
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def tail_cap(forbidden, length):
    # Maximum size in a length-d interval, avoiding forbidden differences.
    for size in range(length,0,-1):
        for positions in combinations(range(length),size):
            if all(j-i not in forbidden for i,j in combinations(positions,2)):
                return size
    return 0


def possible(w, lags=6):
    """Necessary conditions on a prefix of a colouring attaining equality.
    w[0] is unused. Nonnegative integers are the colours.
    """
    n = len(w)-1
    colors = set(w[1:])

    @lru_cache(None)
    def cost(pivots):
        # Count exceptional points already proved absent in this subtree.
        # At a candidate y, only test coordinates y-p inside the known prefix.
        def matches(y):
            return all(y-p>n or w[y-p]==c for p,c in pivots)
        start = max(p for p,c in pivots)+1
        S = [x for x in range(start,n+1) if matches(x)]
        if not S:
            return 0
        x = S[0]
        missed = not any(matches(2*x-p) for p,c in pivots)
        fresh = {w[y-x] for y in S[1:]} - {c for p,c in pivots}
        return int(missed)+sum(cost(pivots+((x,c),)) for c in fresh)

    if any(cost(((0,a),)) for a in colors):
        return False
    for d in range(1, min(lags,n)+1):
        a = w[d]
        missed = int(2*d<=n and w[2*d]!=a)
        incoming = sum(cost(((0,a),(d,b))) for b in colors-{a})
        if incoming+missed > w[1:d+1].count(a)-1:
            return False
        forbidden = tuple(i for i in range(1,d) if w[i]==a)
        outgoing = sum(cost(((0,b),(d,a))) for b in colors-{a})
        if outgoing+missed > tail_cap(forbidden,d)-1:
            return False
    return True


def main():
    layer = [(-1,)]
    for x in range(1,23):
        children = []
        for w in layer:
            banned = {w[i] for i in range(1,(x+1)//2) if w[i]==w[x-i]}
            for c in range(max(w)+2):  # each old colour and one fresh name
                if c not in banned and possible(w+(c,)):
                    children.append(w+(c,))
        layer = children
        print(f'length {x:2d}: {len(layer)}')
        if x==8 and (-1,0,0,1,0,1,1,1,0) not in layer:
            raise ArithmeticError('lost the exact two-colour control')
    if layer:
        raise ArithmeticError('prefix survived')
    print('Equality impossible at all k >= 3.')


if __name__=='__main__':
    main()
