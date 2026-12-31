"""Check complete words against the counting identities directly."""
from collections import Counter
from itertools import combinations
from math import factorial
from pathlib import Path
import os
import subprocess
import sys
import replay

sys.path.insert(0, str(Path('../r56_pi').resolve()))
from ledger_control import witness650


def capacity(f):
    return 2 * sum(factorial(f)//factorial(i) for i in range(f+1))


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def mutate(label, target, message, results):
    try:
        target()
    except ValueError as error:
        require(str(error) == message, f'{label} unexpected failure {error}')
        results[label] = message
        return
    raise RuntimeError('accepted mutation '+label)


def exact(word, fault=''):
    n = len(word)
    w = [None, *word]
    names = set(word)
    f = len(names)-2
    for j in range(2, n+1):
        for i in range(1, min(j, n+1-j)):
            require(not w[i] == w[j] == w[i+j], 'distinct sum')
    out = Counter()
    for z in range(2, min(n//2, 32)+1):
        for t in range(1, z):
            r, a, b = z-t, w[t], w[z]
            if a == b:
                continue
            hits = [y for y in range(r+1, n+1) if (w[y], w[y-r]) == (a,b)]
            carried = [y+t for y in hits if y+t <= n]
            offsets = [n-y for y in hits if y+t > n]
            old = {x for x in carried if w[x] in (a,b)}
            left = t > r and w[t-r] == b and w[2*t] == a
            right = w[z+r] == a and w[2*z] == b
            require(old == ({2*t} if left else set()) | ({2*z} if right else set()), 'slot identity')
            require(all(j-i != r and w[j-i] not in (a,b) for i,j in combinations(sorted(offsets),2)),
                    'tail conflict')
            out['cuts'] += 1
            out['left'] += left
            out['right'] += right
            out['overhang'] += len(offsets)
            children = Counter(w[x] for x in carried if x not in old)
            billed = 0
            for name in names-{a,b}:
                require(children[name] <= capacity(f-1), 'child cap')
                billed += capacity(f-1)-children[name]
            if fault == 'drop_left':
                left = False
            if fault == 'drop_right':
                right = False
            if fault == 'drop_tail':
                offsets = []
            require(len(hits)+billed+2-left-right == capacity(f)+len(offsets), 'exterior identity')
    return dict(out)


def run_tree(args, paired=False, **env):
    base = {k:v for k,v in os.environ.items() if k not in ('PIN','TRACE')}
    return subprocess.run(['build/tree', *map(str, args)], env={**base,**env},
                          timeout=600, capture_output=True, text=True)


def pin_word(word, h, paired=False):
    names = list(dict.fromkeys(word))
    k = len(names)
    d = [capacity(k-1)-word.count(a) for a in names]
    pin = ''.join(chr(65+names.index(c)) for c in word[:h])
    args = [k, sum(d), h, min(16,h), 10000, d[0], d[1]]
    job = run_tree(args, paired=paired,PIN=pin)
    expected = ''.join(f'{names.index(c)} ' for c in word[:h])
    require(job.returncode == 1 and job.stdout.splitlines()[0] == expected and
            job.stdout.endswith(' survivor\n') and not job.stderr, 'C++ rejected real word')
    w = [0]
    for c in word[:h]:
        w.append(1 << names.index(c))
        nxt = replay.check(w, k, sum(d), {1:d[0],2:d[1]}, h, min(16,h),combined=paired)
        require(nxt & (1 << names.index(word[len(w)-1])), 'Python deleted next colour')
    return h


def controls(neg):
    small = list(map(int, '11212221'))
    large = witness650()
    result = {}
    for word, h in ((small,4), (large,60)):
        result[str(len(word))] = dict(exact=exact(word), pinned=pin_word(word,h))
    for fault in ('drop_left', 'drop_right', 'drop_tail'):
        def broken():
            for word in (small,large):
                exact(word, fault)
        mutate(fault, broken, 'exterior identity', neg)
    mutate('recolour3', lambda: exact([1,1,1,*small[3:]]), 'distinct sum', neg)
    stop = run_tree([62,3,60,16,1,2,1])
    require(stop.returncode == 3 and stop.stdout.endswith(' incomplete\n'), 'bad stop')
    neg['actual_node_limit'] = 'incomplete, exit 3'
    invalid = run_tree([62,3,60,16,10000,2,2])
    require(invalid.returncode == 2 and not invalid.stdout, 'bad profile accepted')
    neg['over_budget'] = 'input rejected, exit 2'
    # A failed singleton slot still consumes its unit but must not be forced.
    wrong = run_tree([2,0,4,4,10000,0,0], PIN='AAAA')
    require(wrong.returncode == 0 and wrong.stdout.endswith(' excluded\n'), 'bad pin')
    neg['monochrome_pin'] = 'forbidden prefix excluded'
    # Cumulative demands can pass the count test but collide on the same offset.
    dom = [3]*12
    dom[-1] = 4
    require(not replay.joint(dom,{1:[2],2:[2]}), 'shared slot')
    neg['reuse_tail_slot'] = 'infeasible'
    return result


def pivots(word, fault=""):
    """Reconstruct exact ordinary rows on a complete word, including skipped hits."""
    names = set(word)
    f = len(names)-2
    w = [None, *word]
    count = Counter()
    for r in range(1, min(32,len(word)-1)+1):
        for a in names:
            for b in names-{a}:
                if w[r] not in (a,b):
                    continue
                hits = [y for y in range(r+1,len(w)) if w[y]==a and w[y-r]==b]
                for i,x in enumerate(hits[:5]):
                    after = hits[i+1:]
                    buckets = Counter(w[y-x] for y in after)
                    old = [y for y in after if w[y-x] in (a,b)]
                    require(len(old)<=1, "too many exceptions")
                    old_hits = set(hits).intersection({2*x,2*x-r})
                    require(set(old)==old_hits, "old slot mismatch")
                    if old:
                        mid = w[2*x-r]
                        require(mid in (a,b), "overlap colour")
                        require(fault!="force_first" or mid==a, "forced orientation")
                        require(fault!="force_last" or mid==b, "forced orientation")
                        count['first' if mid==a else 'last']+=1
                    children = [capacity(f-1)-buckets[j] for j in names-{a,b}]
                    require(all(t>=0 for t in children), "negative child")
                    skip = i if fault!="forget_skip" else 0
                    missing = int(not old) if fault!="lose_missing" else 0
                    require(len(hits)+sum(children)+missing==capacity(f)+skip, "pivot balance")
                    count['pivots']+=1
                    count['nonfirst']+=int(i>0)
                    count['missing']+=missing
    return dict(count)


def pivot_controls(neg):
    words = [list(map(int, '11212221')),witness650()]
    answer = {str(len(w)):pivots(w) for w in words}
    for fault in ('forget_skip','lose_missing','force_first','force_last'):
        mutate(fault, lambda:[pivots(w,fault) for w in words],
               'forced orientation' if fault.startswith('force') else 'pivot balance',neg)
    return answer


def pair_controls(neg):
    from packing import arrange
    # The pair occupies slots 0 and 1. A singleton can reuse a compatible
    # slot, but cannot put colour 4 in either. All marginal quotas fit.
    dom=[7]*20
    left=(1,1,1,2)
    right=(2,4,0,0)
    require(arrange(dom,{left:1,(2,2,0,0):1},3),'compatible reuse')
    require(arrange(dom,{left:1},3) and arrange(dom,{right:1},3),'marginals')
    require(not arrange(dom,{left:1,right:1},3),'pair collision accepted')
    neg['pair_vs_single']='incompatible quotas rejected'
    require(not arrange(dom,{(2,1,1,2):2},3),'overlapping pairs accepted')
    neg['two_pairs']='overlap rejected'
    dom[1]=1
    require(not arrange(dom,{(2,1,0,0):2},3),'forbidden gap accepted')
    neg['gap_one']='forbidden difference rejected'
    # Starting at 0 and 3 forbids both colours at the unused slot 1.
    # An extra demand there has to fail; without one, 1 may be empty.
    gap=[3]*12
    gap[1],gap[2]=1,2
    require(arrange(gap,{(1,1,3,2):1},4),'forced unused offset')
    require(not arrange(gap,{(1,1,3,2):1,(2,1,0,0):2},4),'unused offset reuse')
    neg['fill_unused']='conflicting extra demand rejected'
    return {'small_pin':pin_word(list(map(int,'11212221')),4,paired=True),
            'large_pin':pin_word(witness650(),60,paired=True)}


def interior(word):
    """Direct counts at signed interior pivots, without solver cut construction."""
    n = len(word)
    palette = set(word)
    w = [None,*word]
    counts = Counter()
    # Build 3- and 4-point patterns from different subsets on a complete word.
    # Include u with several marks to its right, and zero-hit tables.
    for size in range(3,min(4,len(palette))+1):
        f = len(palette)-size
        for offsets in combinations(range(1,min(17,n//2+1)),size-1):
            r = offsets[-1]
            ps = (0, *offsets)
            for u in range(1,r):
                if u in ps:
                    continue
                colors = [w[abs(p-u)] for p in ps]
                if len(set(colors))!=size:
                    continue
                P = dict(zip(ps,colors))
                free = palette-set(colors)
                hits = {y for y in range(r+1,n+1) if all(w[y-p]==a for p,a in P.items())}
                left = {2*u-p for p in ps if p<u} & hits
                right = {2*p-u for p in ps if p>u and w[2*(p-u)]==P[p]} & hits
                old = {y for y in hits if w[y-u] not in free}
                require(len(left)<=1 and not left & right, 'left collision')
                require(left | right == old,'old hit location')
                children = [capacity(f-1)-sum(w[y-u]==a for y in hits) for a in free]
                require(all(v>=0 for v in children), 'child capacity')
                value = sum(children)+2-len(left)-len(right)
                require(value==capacity(f)-len(hits),'interior balance')
                counts['pivots']+=1
                counts['left']+=len(left)
                counts['right']+=len(right)
                counts['two_right']+=len(right)>=2
                counts['three_old']+=len(old)>=3
                counts['empty']+=not hits
                counts['four_marks']+=size==4
    return dict(counts)


def bridge_controls(neg):
    # Sparse-palette padding by distinct colours keeps a genuine weak word
    # while allowing arbitrarily positioned tests of the old exceptions.
    words = [witness650()]
    # P=(0,A),(p,B),(q,C) at u, all three old slots present.
    # The numbers are checked directly before accepting this construction.
    for u,p,q in [(30,36,40)]:
        raw=list(range(100,100+2*q))
        for mark,colour in [(0,1),(p,2),(q,3)]:
            raw[abs(mark-u)-1]=colour
            for y in [2*u,2*p-u,2*q-u]:
                raw[y-mark-1]=colour
            if mark>u:
                raw[2*(mark-u)-1]=colour
        words.append(raw)
    results=interior(words[0])
    full=words[1]
    broken_slot=full.copy()
    broken_slot[11]=10000
    def evaluate(word, fault=''):
        for x in range(1,len(word)+1):
            for y in range(x+1,len(word)-x+1):
                require(not word[x-1]==word[y-1]==word[x+y-1],'distinct sum')
        u,p,q=30,36,40
        c=[None,*word]
        hits=[y for y in range(q+1,len(c)) if (c[y],c[y-p],c[y-q])==(1,2,3)]
        free=set(word)-{1,2,3}
        old=[y for y in hits if c[y-u] not in free]
        require(set(old)==({42,50,60} if word==full else {50,60}), 'three candidates')
        kids=sum(capacity(len(free)-1)-sum(c[y-u]==b for y in hits) for b in free)
        left=int(2*u in hits)
        right=sum(2*x-u in hits and (fault=='omit_right_gap' or c[2*(x-u)]==c[x-u])
                  for x in (p,q))
        if fault=='one_right':
            right=min(1,right)
        if fault=='omit_left':
            left=0
        if fault=='omit_right':
            right=0
        if fault=='free_child':
            kids=0
        term=2-left-right
        if fault=='clamp':
            term=max(0,term)
        require(kids+term==capacity(len(free))-len(hits),'interior balance')
        return dict(hits=hits,old=old,signed_term=term)
    for mode in ('one_right','omit_left','omit_right','free_child','clamp'):
        mutate(mode,lambda:evaluate(full,mode),'interior balance',neg)
    mutate('omit_right_gap',lambda:evaluate(broken_slot,'omit_right_gap'),'interior balance',neg)
    return dict(complete650=results,triple=evaluate(full),gap_changed=evaluate(broken_slot))
