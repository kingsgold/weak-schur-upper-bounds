"""Independent verifier/search. Prefix labels are one-hot. Nonpositive
coordinates are the tail: -i denotes N-i. No C++ code or trace is loaded."""
from functools import lru_cache
from itertools import combinations
from collections import defaultdict
import sys


class Reject(Exception):
    pass


@lru_cache(maxsize=65536)
def best(allowed, forbidden):
    """Maximum size and intersection of all optima. Split at the last bit."""
    if not allowed or not forbidden:
        return allowed.bit_count(), allowed
    top = allowed.bit_length() - 1
    b = 1 << top
    rem = allowed ^ b
    with_n, with_m = best(rem & ~(forbidden >> (16-top)), forbidden)
    without_n, without_m = best(rem, forbidden)
    if without_n > with_n + 1:
        return without_n, without_m
    if without_n == with_n + 1:
        return without_n, with_m & without_m
    return with_n + 1, b | with_m


def packed(dom, t, a, gap=0, b=0):
    # forbidden stores distance j at bit 16-j
    possible = forbidden = 0
    for j in range(t):
        if dom[-j] & a and (not b or dom[-j-gap] & b):
            possible |= 1 << j
        if j and (dom[j] == a or (b and (dom[j] == b or j == gap))):
            forbidden |= 1 << (16-j)
    count, must = best(possible, forbidden)
    literals = []
    while must:
        j = must.bit_length()-1
        must ^= 1 << j
        literals.append((-j, a))
        if b:
            literals.append((-j-gap, b))
    return count, literals


def joint(dom, deadlines):
    # Select offsets in deadline order, separately tracking each colour.
    tasks = []
    choices = {}
    incompatible = {}
    for a, dates in deadlines.items():
        if not dates:
            continue
        places = [i for i in range(dates[-1]) if dom[-i] & a]
        if len(places) < len(dates):
            return False
        choices[a] = places
        incompatible[a] = {i: sum(1 << j for j in places if i != j and
                                dom[abs(j-i)] == a) for i in places}
        tasks.extend((d, a) for d in dates)
    tasks.sort()
    if any(t <= i for i, (t, _) in enumerate(tasks)):
        return False
    taken = defaultdict(int)

    def assign(idx, occupied):
        if idx == len(tasks):
            return True
        limit, a = tasks[idx]
        prev = taken[a]
        for i in choices[a]:
            if i >= limit:
                break
            if prev >> i or occupied >> i & 1 or incompatible[a][i] & prev:
                continue
            # Assign in increasing order for each colour, preserving deadlines.
            taken[a] = prev | (1 << i)
            if assign(idx+1, occupied | (1 << i)):
                return True
        taken[a] = prev
        return False
    return assign(0, 0)


# Offsets in this implementation stay in the original reference frame.
# In particular a child of an exterior cut can have a negative mark.
@lru_cache(maxsize=65536)
def candidates(marks, u):
    high = max(p for p, _ in marks)
    left = []
    right = []
    for p, _ in marks:
        if p < u:
            y = 2*u-p
            if y > high:
                left.append((p,tuple((y-q, b) for q,b in marks)))
        elif 2*p-u > high:
            right.append(tuple((2*p-u-(u if q==p else q), b) for q,b in marks))
    return left, right, high


def subcuts(w, marks, later, extra):
    """Select cuts of one child. 'extra' carries all its interior pivots."""
    if later:
        yield split(w, marks, later, extra, later[0], 0)
    for u in extra:
        yield split(w, marks, later, extra, u, 0)


def split(w, marks, hits, internal, u, skipped):
    left, right, high = candidates(marks, u)
    children = []
    if len(marks) < 6:
        old = {a for _,a in marks}
        groups = defaultdict(list)
        inside = defaultdict(list)
        # Generate possible internal pivots by extending the parent's
        # matches. A skipped hit may qualify even if the new list is empty.
        for x in internal:
            if x != u:
                inside[w[abs(u-x)]].append(x)
        for x in hits:
            if x < u:
                inside[w[u-x]].append(x)
            elif x > u:
                groups[w[x-u]].append(x)
        for b in (inside.keys() | groups.keys()) - old:
            lst = groups[b]
            options = list(subcuts(w, marks+((u,b),), lst, inside.get(b, ())))
            if options:
                children.append(options)
    # Room for one candidate from the left and each geometrically
    # possible right one. Ordinary cuts also consume the hit at u.
    # Interior cuts keep that unit. Colour tests follow at pricing.
    return None, int(u < high)-skipped-len(right), left, right, children


def external(w, a, b, r, t, hits, internal):
    z = r+t
    right = [((2*z, b),(z+r, a))]
    if t>r and w[t-r]==b:
        right.append(((2*t,a),))
    children = []
    # Marks 0,r and the cut -t. Only y+t in the prefix is known.
    groups = defaultdict(list)
    for y in hits:
        if y+t < len(w) and w[y+t] not in (a,b):
            groups[w[y+t]].append(y)
    marks = ((0,a),(r,b))
    for x in internal:
        groups[w[x+t]]
    for v in range(1,t):
        if w[v]==a and w[v+r]==b:
            groups[w[t-v]]
    for j,lst in groups.items():
        if j in (a,b):
            continue
        inner = [u for u in internal if w[u+t]==j]
        inner.extend(-v for v in range(1,t) if w[v]==a and w[v+r]==b and w[t-v]==j)
        opts = list(subcuts(w, marks+((-t,j),), lst, inner))
        if opts:
            children.append(opts)
    return (t,a,r,b), 2-len(right), None, right, children


def make_rows(w, tail, lag=60):
    n = len(w)-1
    for r in range(1, min(n,lag)+1):
        owner = w[r]
        seen = defaultdict(list)
        inner = defaultdict(list)
        outer = defaultdict(list)
        for y in range(r+1,n+1):
            a,b = w[y],w[y-r]
            if a != b and owner in (a,b):
                seen[a,b].append(y)
                outer[b,a].append(y-r)
        for u in range(1,r):
            a,b = w[u],w[r-u]
            if a != b and owner in (a,b):
                inner[a,b].append(u)
        rows = ([],[])
        for a,b in seen.keys() | inner.keys() | outer.keys():
            hits = seen.get((a,b),())
            inside = inner.get((a,b),())
            marks = ((0,a),(r,b))
            cell = [split(w,marks,hits,inside,y,i) for i,y in enumerate(hits[:5])]
            for u in inside:
                cell.append(split(w,marks,hits,inside,u,0))
            for t in outer.get((a,b),()):
                cell.append(external(w,a,b,r,t,hits,inside))
            rows[owner!=a].append(cell)
        yield owner, r, w[1:r+1].count(owner), rows[0]
        yield owner, r, 0, rows[1]


def price(dom, cell, quota=None, tail=16):
    peak = 0
    must = []
    exterior = []
    for shift, base, left, right, children in cell:
        cost = base
        forces = []
        if left is not None:
            live = []
            for p,bundle in left:
                for i,a in bundle:
                    if not dom[i]&a:
                        break
                else:
                    live.append((p,bundle))
            if not live:
                cost += 1
            elif len(live)==1:
                forces.extend(live[0][1])
            elif len(live)==2:
                (p,first),(q,second) = live
                # Both possible exceptions require a colour at 2u-p-q.
                i = first[0][0] - q  # the first mark always has offset zero
                a,b = dict(first)[i],dict(second)[i]
                forces.append((i,a|b))
        for bundle in right:
            for i,a in bundle:
                if not dom[i]&a:
                    cost += 1
                    break
            else:
                forces.extend(bundle)
        for child in children:
            value,req = price(dom,child)
            cost += value
            forces.extend(req)
        if shift:
            exterior.append((shift,cost))
            rebate,lits = packed(dom,*shift) if shift[0]+shift[2]<=tail else (shift[0],[])
            cost -= rebate
            forces.extend(lits)
        if cost > peak:
            peak,must = cost,forces
        elif cost == peak:
            must.extend(forces)
    if quota is not None:
        if exterior:
            quota.append([(shift,raw-peak) for shift,raw in exterior])
    return peak,must


def check(w, width, total, fixed, horizon, tail, combined=True):
    full = (1 << width)-1
    dom = [full]*(2*horizon+1+tail)
    # Zero and negative indices are symbolic terminal coordinates.
    known = defaultdict(list)
    pending = list(enumerate(w[1:], 1))

    def forbid(i, a):
        v = dom[i]
        if not v & a:
            return
        if v == a:
            raise Reject
        dom[i] = v ^ a
        if not (dom[i] & (dom[i]-1)):
            pending.append((i, dom[i]))

    def propagate():
        while pending:
            i, a = pending.pop()
            if not dom[i] & a:
                raise Reject
            dom[i] = a
            for j in known[a]:
                if min(i, j) > 0:
                    if i+j <= horizon*2:
                        forbid(i+j, a)
                    if abs(i-j) != min(i, j):
                        forbid(abs(i-j), a)
                elif max(i, j) <= 0:
                    forbid(abs(i-j), a)
                else:
                    s, x = min(i, j), max(i, j)
                    if -tail < s-x:
                        forbid(s-x, a)
                    if s+x <= 0:
                        forbid(s+x, a)
            known[a].append(i)

    # Mark initial singletons before processing any incident pair.
    for i, a in pending:
        dom[i] = a
    propagate()
    groups = []
    source = make_rows(w, tail, 60 if combined else 32)
    while True:
        needs = []
        lb = defaultdict(int, fixed)
        budget = total-sum(lb.values())
        for row in source:
            if source is not groups:
                groups.append(row)
            a, r, head, cells = row
            if head:
                capacity, keep = head, []
            elif r>tail:
                capacity,keep = r,[]
            else:
                capacity, keep = packed(dom, r, a)
            need = 1
            if dom[2*r] & a:
                keep.append((2*r, a))
            else:
                need += 1
            extras = []
            for c in cells:
                deficit, consequences = price(dom, c, extras, tail)
                need += deficit
                keep.extend(consequences)
            if a in fixed and need > capacity+fixed[a]:
                raise Reject
            if need-capacity>lb[a]:
                budget-=need-capacity-lb[a]
                if budget<0:
                    raise Reject
                lb[a]=need-capacity
            needs.append((a, r, head, capacity, keep, need, extras))
        source=groups
        budget = total - sum(lb.values())
        if budget < 0:
            raise Reject
        changed = False
        deadlines = defaultdict(list)
        quotas = defaultdict(int)
        timeline = defaultdict(dict)
        def ask(colour, when, minimum):
            if minimum>0:
                table=timeline[colour]
                table[when]=max(minimum,table.get(when,0))
        for a, r, head, cap, keep, need, extras in needs:
            demand = need-lb[a]-(0 if a in fixed else budget)
            if not head and r<=tail and demand > len(deadlines[a]):
                deadlines[a].extend([r]*(demand-len(deadlines[a])))
            if not head:
                ask(a,r,demand)
            slack=cap-demand
            for cell in extras:
                for pair,amount in cell:
                    t,first,gap,second=pair
                    z=amount-slack
                    if z>0:
                        ask(second if head else first, t+r if head else t, z)
                        if t<=14 and t+r<=tail:
                            quotas[pair] = max(quotas[pair],z)
            # For each deadline, pick one best improvement per partner.
            for t in {p[0] for cell in extras for p,x in cell if x>0}:
                bonus=sum(max([0]+[x for p,x in cell if p[0]<=t]) for cell in extras)
                ask(a,t if head else t+r,bonus+(-slack if head else demand))
            if demand == cap:
                for i, colour in keep:
                    if not dom[i] & colour:
                        raise Reject
                    if (dom[i] & colour) != dom[i]:
                        dom[i] &= colour
                        changed = True
                        if dom[i].bit_count()==1:
                            pending.append((i, dom[i]))
        if not changed:
            events=defaultdict(int)
            for colour, bounds in timeline.items():
                filled=0
                for t,amount in sorted(bounds.items()):
                    if amount<=filled:
                        continue
                    events[t]+=amount-filled
                    filled=amount
                    if t<=min(14,tail):
                        if packed(dom,t,colour)[0]<amount:
                            raise Reject
                        quotas[t,colour,0,0]=amount
            filled=0
            for t,increase in sorted(events.items()):
                filled+=increase
                if filled>t:
                    raise Reject
            if not joint(dom, deadlines):
                raise Reject
            from packing import arrange
            if not arrange(dom, quotas, tail):
                raise Reject
            return dom[len(w)]
        propagate()


def explore(width, total, h, tail, cap, a, b, emit=None, combined=True):
    fixed = {c: d for c,d in ((1, a), (2, b)) if d >= 0}
    nodes = edges = depth = peak = 0

    def dfs(w, used, options):
        nonlocal nodes, edges, depth, peak
        nodes += 1
        if nodes > cap:
            raise RuntimeError("node limit")
        depth = max(depth, len(w)-1)
        if len(w) > h:
            raise RuntimeError("survivor")
        for name in range(min(width, used+1)):
            if not options >> name & 1:
                continue
            nxt = w + [1 << name]
            edges += 1
            peak = max(peak, name+1)
            if emit:
                emit(bytes(x.bit_length() for x in nxt[1:]))
            try:
                free = check(nxt, width, total, fixed, h, tail, combined)
            except Reject:
                continue
            dfs(nxt, max(used, name+1), free)
    dfs([0], 0, 1)
    return nodes, edges, depth, peak


if __name__ == '__main__':
    print(explore(*map(int, sys.argv[1:])))
