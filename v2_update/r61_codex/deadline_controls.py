"""Ground-truth rows counted by scanning complete words, without solving domains."""
from collections import Counter
from controls import witness650, require, capacity, mutate


def direct(word, fault=''):
    res=Counter()
    n=len(word)
    c=[None,*word]
    colours=set(word)
    k=len(colours)
    for r in range(1,min(n//2,60)+1):
        a=c[r]
        d=capacity(k-1)-word.count(a)
        m=int(c[2*r]!=a)
        if not d and a not in c[1:r] and 3*r<=n:
            b=c[3*r]
            tail=[i for i in range(2*r) if c[n-i]==a and c[n-i-r]==b]
            credit=int(6*r<=n and c[4*r]==a and c[6*r]==b)
            require(c[2*r]==a and a!=b,'full row')
            require(len(tail)+(0 if fault=='lose_credit' else credit)>=2,'terminal pairs')
            res['full_root']+=1
            res['refunded']+=credit
        for out in [False,True]:
            partners=colours-{a}
            hits={b:[] for b in partners}
            for y in range(r+1,n+1):
                owner,other=(c[y-r],c[y]) if out else (c[y],c[y-r])
                if owner==a and other!=a:
                    hits[other].append(y)
            delta={b:capacity(k-2)-len(ys) for b,ys in hits.items()}
            require(min(delta.values())>=0,'capacity')
            border=word[-r:].count(a) if out else word[:r].count(a)
            require(d+border==1+m+sum(delta.values()),'row')
            # Start each partner at its true deficit. Include a cut only
            # when both negative-pivot colour equalities actually hold.
            raw=delta.copy()
            chosen={b:[] for b in partners}
            for t in range(1,min(60,n//2)-r+1):
                owner,other=(c[t+r],c[t]) if out else (c[t],c[t+r])
                if owner==a and other!=a:
                    b=other
                    inside=Counter(c[y+t] for y in hits[b] if y+t<=n)
                    debit=sum(capacity(k-3)-inside[j] for j in partners-{b})
                    val=2+debit-inside[a]-inside[b]
                    ids=[n-y for y in hits[b] if y+t>n]
                    require(val==delta[b]+len(ids),'raw conservation')
                    if val>raw[b]:
                        raw[b]=val
                        chosen[b]=ids
                anchors=[i for xs in chosen.values() for i in xs]
                require(len(set(anchors))==len(anchors),'same anchor twice')
                if anchors and fault=='duplicate':
                    anchors.append(anchors[-1])
                require(sum(raw.values())==sum(delta.values())+len(set(anchors))==
                        sum(delta.values())+len(anchors),'anchor conservation')
                horizon=t+(r if out and fault!='omit_lag' else 0)
                due=1+m+sum(raw.values())-d-(border if not out and fault!='drop_head' else 0)
                require(due<=word[-horizon:].count(a),'deadline')
                res['rows_at_t']+=1
                res['simultaneous']+=sum(bool(l) for l in chosen.values())>=2
                res['beyond16']+=bool(anchors) and r+t>16
                res['tight']+=due==word[-horizon:].count(a)
    return dict(res)


def stress(neg):
    small=list(map(int,'11212221'))
    large=witness650()
    result={str(len(w)):direct(w) for w in (small,large)}
    require(result['8']['refunded']>0 and result['650']['simultaneous']>0
            and result['650']['beyond16']>0,'insufficient cases')
    for name,why in [('duplicate','anchor conservation'), ('omit_lag','deadline'),
                     ('drop_head','deadline'), ('lose_credit','terminal pairs')]:
        mutate(name,lambda:[direct(w,name) for w in (small,large)],why,neg)
    return result


def regression(neg):
    """A real r60 search-frontier path, checked afresh with no trace input."""
    from controls import replay,run_tree
    import importlib.util
    spec=importlib.util.spec_from_file_location('previous_replay','../r60_codex/replay.py')
    old=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    names=[0,0,1,0,2,1,3,4,5,2,6,1,7,3,8,4,9,5,10,8,11,6,12,13,8,7,14,3,15,8,
           16,4,17,9,11,5,18,10,19,13,20,11,21,6,14,12,0,13,3,22,23,7,24,14,17,4,0,15,25,26]
    pin=''.join(chr(65+i) for i in names)
    def until(mod):
        allowed=1
        word=[0]
        for i,x in enumerate(names,1):
            if not allowed&(1<<x):
                return i
            word.append(1<<x)
            try:
                allowed=mod.check(word,62,5,{1:3,2:1,4:1},60,16)
            except mod.Reject:
                return i
        return 61
    require(len(pin)==60 and until(old)==61,'old search frontier')
    fail=until(replay)
    require(fail<=60,'new search did not cut former path')
    job=run_tree([62,5,60,16,1000,3,1,2],PIN=pin)
    require(job.returncode==0 and job.stdout.endswith(' excluded\n') and
            f'depth={fail-1} ' in job.stdout and not job.stderr,'new pin parity')
    neg['old_survivor']='cut at position '+str(fail)
    return dict(former_depth=60,first_rejected=fail,ordinals=names)
