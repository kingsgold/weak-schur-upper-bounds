"""For both unrestricted suites, check coverage before comparing preorder paths."""
import re,sys,json
from pathlib import Path
"""Check complete words against the counting identities directly."""
from collections import Counter
from itertools import combinations
from math import factorial
import os
import subprocess
import replay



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


def bridge_controls(neg):
    # Sparse-palette padding by distinct colours keeps a genuine weak word
    # while allowing arbitrarily positioned tests of the old exceptions.
    words = []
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
    full=words[0]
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
    return dict(triple=evaluate(full),gap_changed=evaluate(broken_slot))

PAT=re.compile(r'(?:extra=(\d+),(-?\d+) )?a=(\d+) b=(\d+) k=(\d+) D=(\d+) H=(\d+) L=(\d+) nodes=(\d+) edges=(\d+) depth=(\d+) peak=(\d+) excluded')

# Audit scope fixed separately from the producer.
if Path.cwd().name == 'uniform':
    SCOPES={(62,5):(60000,set())}
    SPLIT={(62,5):{(1,3),(2,2),(3,0),(3,1),(4,0)}}
else:
    require(Path.cwd().name=='five','unknown suite')
    SCOPES={(5,6):(50000,set()),(8,5):(50000,set())}
    SPLIT={(5,6):set(),(8,5):{(3,0),(3,1),(4,0)}}


def cover(data):
    # Check *every* assignment. Beyond rank 59, all actual colours
    # are invisible even on a length-60 attempt. A row with reservations
    # of 61 represents an assignment iff none of the replaced ranks
    # was tried. The peak itself is independently replayed later.
    used=set()
    for (k,d),(cap,missing) in SCOPES.items():
        for s in range(d+1):
            for b in range(s+1):
                a=s-b
                if (a,b) in missing:
                    continue
                root=(k,d,60,16,cap,a,b)
                amount=d-s if (a,b) in SPLIT[k,d] else 0
                require(0<=amount<=2,'arity')
                if not amount:
                    require(root in data,'coverage')
                    used.add(root)
                    continue
                representatives={q[7:]:int(PAT.fullmatch(row['receipt']).groups()[-1])
                                 for q,row in data.items() if q[:7]==root and len(q)==7+amount}
                ranks=range(2,61 if k==62 else k)
                cases=[(i,) for i in ranks] if amount==1 else [
                       (i,j) for j in ranks for i in ranks if i<=j]
                for case in cases:
                    hits=[]
                    for res,peak in representatives.items():
                        if all(y==x or (k==62 and y==61 and x>=peak)
                               for x,y in zip(case,res)):
                            hits.append((*root,*res))
                    require(len(hits)==1,'coverage')
                    used.update(hits)
    require(used==set(data),'coverage')


def decode(rows):
    data={}
    for row in rows:
        require(set(row)=={'receipt','attempts'},'schema')
        m=PAT.fullmatch(row['receipt'])
        require(m is not None,'receipt')
        a,b,k,d,h,l,n,e,depth,peak=map(int,m.groups()[2:])
        r=() if m[1] is None else (int(m[1]),) if m[2]=='-1' else (int(m[1]),int(m[2]))
        require((k,d) in SCOPES and (h,l)==(60,16),'scope')
        key=(k,d,h,l,SCOPES[k,d][0],a,b,*r)
        require(key not in data,'duplicate')
        require(tuple(sorted(r))==r and all(2<=i<k for i in r),'coverage')
        require(0<n<=key[4] and e==len(row['attempts']) and depth<h
                and 1<=peak<=min(k,depth+1),'stats')
        require(2*h+l <= (5*capacity(4) if k>=5 else k*capacity(k-1))-d,'geometry')
        data[key]=row
    cover(data)
    return data


def compare(row,trace,counts):
    require(row['attempts']==trace,'wrong path')
    require(tuple(map(int,PAT.fullmatch(row['receipt']).groups()[-4:]))==counts,'count mismatch')


def damage(rows,neg):
    mutate('omit_last',lambda:decode(rows[:-1]),'coverage',neg)
    mutate('omit_first',lambda:decode(rows[1:]),'coverage',neg)
    mutate('duplicate',lambda:decode(rows+[rows[0]]),'duplicate',neg)
    mutate('inject',lambda:decode([dict(rows[0],answer=1),*rows[1:]]),'schema',neg)
    def edit(a,b):
        return [dict(rows[0],receipt=rows[0]['receipt'].replace(a,b)),*rows[1:]]
    for a,b,why in [('excluded','survivor','receipt'),('excluded','incomplete','receipt'),
                    ('H=60','H=65','scope'),('L=16','L=17','scope'),
                    (' k=',' k=99','scope'),(' D=',' D=99','scope')]:
        mutate('change_'+b.strip(),lambda:decode(edit(a,b)),why,neg)
    split=[r for r in rows if r['receipt'].startswith('extra=')]
    if split:
        mutate('omit_rank',lambda:decode([r for r in rows if r is not split[-1]]),'coverage',neg)
        bad=dict(split[0],receipt=re.sub('extra=[0-9]+,','extra=1,',split[0]['receipt']))
        mutate('invalid_rank',lambda:decode([bad if r is split[0] else r for r in rows]),'coverage',neg)
        if 'extra=61,' in split[0]['receipt']:
            victim=next(r for r in split if r['receipt'].startswith('extra=2,'))
            mutate('overgeneralise_peak',lambda:decode([r for r in rows if r is not victim]),'coverage',neg)
    for name,args in [('wrong_reserve',[8,5,60,16,20,3,0,2]),('descending',[8,5,60,16,20,3,0,3,2]),
                      ('early_rank',[8,5,60,16,20,3,1,1]),('out_of_range',[8,5,60,16,20,3,1,8])]:
        job=run_tree(args)
        require(job.returncode==2 and not job.stdout and not job.stderr,'reserve control')
        neg[name]='rejected input'
    row=rows[0]
    trace=row['attempts']
    counts=tuple(map(int,PAT.fullmatch(row['receipt']).groups()[-4:]))
    for name,bad in [('rename',['B',*trace[1:]]),('omit_edge',trace[:-1]),
                     ('swap_edges',[trace[1],trace[0],*trace[2:]])]:
        mutate(name,lambda:compare(dict(row,attempts=bad),trace,counts),'wrong path',neg)
    for i,name in enumerate(('nodes','edges','depth','peak')):
        c=list(counts)
        c[i]+=1
        mutate(name,lambda:compare(row,trace,tuple(c)),'count mismatch',neg)


def run():
    from forest import replay_all
    import produce
    neg={}
    small=list(map(int,'11212221'))
    exact(small)
    require(pin_word(small,4,True)==4,'positive control')
    sample=bridge_controls(neg)
    mutate('recolour3', lambda: exact([1,1,1,*small[3:]]), 'distinct sum', neg)
    stop=run_tree([62,3,60,16,1,2,1])
    require(stop.returncode==3 and stop.stdout.endswith(' incomplete\n'),'node cap')
    neg['node_cap']='exit 3'
    bad=run_tree([62,3,60,16,10000,2,2])
    require(bad.returncode==2 and not bad.stdout,'budget check')
    neg['overspend']='exit 2'
    produce.run()
    rows=[json.loads(s) for s in Path('runs/trace.jsonl').read_text().splitlines()]
    data=decode(rows)
    damage(rows,neg)
    keys=sorted(data)
    seen=set()
    stats=[]
    for key,trace,counts in replay_all(keys,int(os.environ['JOBS'])):
        require(key not in seen,'repeated replay')
        seen.add(key)
        compare(data[key],trace,counts)
        n,e,h,p=counts
        require(e==len(trace) and h+1==max(map(len,trace)) and
                chr(64+p)==max(map(max,trace)), 'observed peaks')
        require(all(s[0]=='A' and all(ord(c)<=1+ord(max(s[:i]))
                    for i,c in enumerate(s) if i) for s in trace),'order')
        stats.append((key,n,e,h,p))
    require(seen==set(keys),'lost tree')
    totals=[]
    for k,d in SCOPES:
        group=[t for t in stats if t[0][:2]==(k,d)]
        if group:
            totals.append([k,d,len({t[0][5:7] for t in group}),len(group),
                           sum(t[1] for t in group),sum(t[2] for t in group),
                           max(t[3] for t in group),max(t[4] for t in group)])
    report=dict(rows=totals,controls=neg,small=small,pivot=sample)
    print('SUMMARY',json.dumps(report,sort_keys=True),flush=True)

if __name__=='__main__':
    if sys.argv[1:] == ['--bad-word']:
        exact([1,1,1,1,2,2,2,1])
    else:
        run()
